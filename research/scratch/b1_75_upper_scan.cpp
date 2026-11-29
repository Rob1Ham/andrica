// Exhaustive finite companion to b1_75_upper_scan.py. No floating arithmetic.
#include <algorithm>
#include <array>
#include <cassert>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <fstream>
#include <string_view>
#include <vector>
using Fixed = int64_t;
using Wide = __int128_t;
constexpr Fixed WeightScale = 1000000000000LL;
constexpr Fixed LogScale = (Fixed(1) << 55);
struct Interval {
    Fixed lo = 0, hi = 0;
};
Interval add(Interval x, Interval y) {
    return {x.lo + y.lo, x.hi + y.hi};
}
Interval sub(Interval x, Interval y) {
    return {x.lo - y.hi, x.hi - y.lo};
}
Interval twice(Interval x) {
    return {2 * x.lo, 2 * x.hi};
}
Fixed floor_div(Wide n, Wide d) {
    return n >= 0 ? Fixed(n / d) : -Fixed((-n + d - 1) / d);
}
Fixed ceil_div(Wide n, Wide d) {
    return -floor_div(-n, d);
}
Interval multiply(Interval x, Interval y) {
    assert(x.lo >= 0 && y.lo >= 0);
    return {floor_div(Wide(x.lo) * y.lo, WeightScale), ceil_div(Wide(x.hi) * y.hi, WeightScale)};
}
Interval clip_unit(Interval x) {
    return {std::max<Fixed>(0, x.lo), std::min<Fixed>(WeightScale, x.hi)};
}
Interval pow42(Interval x) {
    Interval x2 = multiply(x, x), x4 = multiply(x2, x2), x8 = multiply(x4, x4);
    Interval x16 = multiply(x8, x8), x32 = multiply(x16, x16);
    return clip_unit(multiply(multiply(x32, x8), x2));
}
Interval endpoint_correction(Interval x) {
    Interval y{WeightScale - x.hi, WeightScale - x.lo};
    return sub(multiply(x, pow42(y)), multiply(y, pow42(x)));
}
// For x=(n-b)/(n+b)<=1/3, floor x and x^2 on grid LogScale. Every odd power
// is short by <2 units, by induction with contraction <=1/9. Dividing
// and rounding loses <1 more. The first 16 terms in 2 atanh(x) lose
// <96 grid units and the remaining geometric tail is <1 grid unit.
Fixed log_mantissa_lower(int n, int b) {
    Fixed x = floor_div(Wide(n - b) * LogScale, n + b), x2 = floor_div(Wide(x) * x, LogScale);
    Fixed xp = x, h = 0;
    for (int k = 0; k < 16; k++) {
        h += xp / (2 * k + 1);
        xp = floor_div(Wide(xp) * x2, LogScale);
    }
    return 2 * h;
}
Interval log_integer(int n) {
    int k = 31 - __builtin_clz(unsigned(n));
    static const Fixed log2 = log_mantissa_lower(2, 1);
    Fixed low = k * log2 + log_mantissa_lower(n, 1 << k);
    return {low, low + 100 * (k + 1)};
}
Interval ratio(Interval logq, Interval logn) {
    return clip_unit({floor_div(Wide(logq.lo) * WeightScale, logn.hi),
                      ceil_div(Wide(logq.hi) * WeightScale, logn.lo)});
}
struct SiteScores {
    Interval j{}, r{};
    int prime = 0;
};
struct Arithmetic {
    std::vector<int> least_factor;
    std::vector<Interval> logs;
    explicit Arithmetic(int end) : least_factor(end + 1), logs(end + 1) {
        for (int a = 2; a <= end; a++) {
            if (least_factor[a] == 0) {
                logs[a] = log_integer(a);
                least_factor[a] = a;
                if (a <= end / a) {
                    for (int k = a * a; k <= end; k += a) {
                        if (!least_factor[k]) {
                            least_factor[k] = a;
                        }
                    }
                }
            }
        }
    }
    SiteScores measure(int n, int z, int mark) const {
        if (least_factor[n] == n) {
            return {{}, {}, 1};
        }
        if (least_factor[n] <= z) {
            return {};
        }
        std::array<int, 9> prime_factors{};
        int k = 0;
        for (int v = n; v > 1;) {
            int a = least_factor[v];
            if (k && prime_factors[k - 1] == a) {
                return {};
            }
            prime_factors.at(k++) = a;
            v /= a;
        }
        assert(k >= 2 && k <= 5);
        Interval log_site{};
        for (int i = 0; i < k; i++) {
            log_site = add(log_site, logs[prime_factors[i]]);
        }
        std::array<Interval, 5> t{}, e{};
        Interval J{WeightScale, WeightScale}, mark_weight{};
        int m = 0;
        for (int i = 0; i < k; i++) {
            t[i] = ratio(logs[prime_factors[i]], log_site);
            if (k == 3 || prime_factors[i] <= mark) {
                e[i] = endpoint_correction(t[i]);
            }
            if (prime_factors[i] <= mark) {
                m++;
                mark_weight = add(mark_weight, add({WeightScale, WeightScale}, add(t[i], e[i])));
            }
        }
        if (k == 2) {
            J = add(J, twice(t[0]));
        }
        if (k == 3) {
            for (int i = 0; i < 3; i++) {
                J = add(J, twice(e[i]));
            }
        }
        if (k == 4) {
            J = {};
            for (int i = 0; i < 4; i++) {
                for (int a = i + 1; a < 4; a++) {
                    Interval credit = sub({WeightScale, WeightScale}, twice(add(t[i], t[a])));
                    J = sub(J, {std::max<Fixed>(0, credit.lo), std::max<Fixed>(0, credit.hi)});
                }
            }
        }
        if (k == 5) {
            std::array<Interval, 32> powers{};
            for (int mask = 0; mask < 32; mask++) {
                Interval x{};
                for (int i = 0; i < k; i++) {
                    if (mask & (1 << i)) {
                        x = add(x, t[i]);
                    }
                }
                powers[mask] = pow42(clip_unit(x));
            }
            for (int i = 0; i < k; i++) {
                int needed = 31 ^ (1 << i);
                Interval hits{};
                for (int mask = needed;; mask = (mask - 1) & needed) {
                    if (__builtin_popcount(unsigned(needed ^ mask)) % 2) {
                        hits = sub(hits, powers[mask]);
                    } else {
                        hits = add(hits, powers[mask]);
                    }
                    if (mask == 0) {
                        break;
                    }
                }
                J = add(J, twice(multiply(t[i], clip_unit(hits))));
            }
        }
        J = sub(J, mark_weight);
        // R adds back exactly the credit removed at every single-mark triple.
        return {J, (k == 3 && m == 1) ? Interval{} : J, 0};
    }
};
struct CutoffEvent {
    int start, z, mark;
};
Interval normalize(Interval x, Interval logp, int h) {
    Wide a = Wide(x.lo) * (x.lo < 0 ? logp.hi : logp.lo);
    Wide b = Wide(x.hi) * (x.hi < 0 ? logp.lo : logp.hi);
    return {floor_div(a, Wide(h) * LogScale), ceil_div(b, Wide(h) * LogScale)};
}
int main(int argc, char **argv) {
    if (argc != 3) {
        return 2;
    }
    int end = 0;
    const std::string_view limit_text(argv[1]);
    const auto limit_end = limit_text.data() + limit_text.size();
    auto parsed = std::from_chars(limit_text.data(), limit_end, end);
    if (parsed.ec != std::errc{} || parsed.ptr != limit_end || end < 2 || end > 10000000) {
        return 2;
    }
    int root = 0;
    while ((root + 1) * (root + 1) <= 4 * end) {
        root++;
    }
    std::ifstream ef(argv[2]);
    std::vector<CutoffEvent> events;
    CutoffEvent ent;
    while (ef >> ent.start >> ent.z >> ent.mark) {
        events.push_back(ent);
    }
    assert(!events.empty() && events[0].start == 2);
    Arithmetic arithmetic(end + root + 1);
    std::deque<SiteScores> sites;
    int first = 0, last = -1, height_root = 0, prime_count = 0;
    Interval J{}, R{};
    size_t ix = 0;
    for (int p = 2; p <= end; p++) {
        if (arithmetic.least_factor[p] == p) {
            size_t old = ix;
            while (ix + 1 < events.size() && events[ix + 1].start <= p) {
                ix++;
            }
            while ((height_root + 1) * (height_root + 1) <= 4 * p) {
                height_root++;
            }
            int h = height_root + 1;
            if (ix != old || !first || p >= last) {
                sites.clear();
                first = p + 1;
                last = p;
                J = {};
                R = {};
                prime_count = 0;
            }
            while (first <= p) {
                auto x = sites.front();
                sites.pop_front();
                first++;
                // Remove the previously stored endpoints exactly.
                J.lo -= x.j.lo;
                J.hi -= x.j.hi;
                R.lo -= x.r.lo;
                R.hi -= x.r.hi;
                prime_count -= x.prime;
            }
            while (last < p + h) {
                auto x = arithmetic.measure(++last, events[ix].z, events[ix].mark);
                sites.push_back(x);
                J = add(J, x.j);
                R = add(R, x.r);
                prime_count += x.prime;
            }
            assert(int(sites.size()) == h);
            auto j = normalize(J, arithmetic.logs[p], h), r = normalize(R, arithmetic.logs[p], h);
            auto v = normalize({Fixed(prime_count) * WeightScale, Fixed(prime_count) * WeightScale},
                               arithmetic.logs[p], h);
            std::printf("%d %d %d %lld %lld %lld %lld %lld %lld\n", p, h, prime_count,
                        (long long)j.lo, (long long)j.hi, (long long)r.lo, (long long)r.hi,
                        (long long)v.lo, (long long)v.hi);
        }
    }
}
