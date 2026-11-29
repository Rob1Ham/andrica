"""Certify the mean left when only sites with two small marked primes give a credit."""

from fractions import Fraction

from b1_62_buchstab_budget import Buchstab, OMEGA_MESH, SCALE, log_box

F = Fraction
z = F(1, 6)
v = F(19, 100)
m = 42


def log_lower(x):
    return F(log_box(x)[0], SCALE)


def log_upper(x):
    return F(log_box(x)[1], SCALE)


def triple_band(beta, cells=240):
    # For the tested cutoffs beta < (1-v)/2, the upper limit of the middle factor is fixed.
    lo = hi = F(0)
    step = (v - z) / cells
    for i in range(cells):
        left = z + i * step
        right = left + step
        # (s-v)/(s-beta) is decreasing in s and s=1-t.
        a = beta * (1 - left - v) / (v * (1 - left - beta))
        b = beta * (1 - right - v) / (v * (1 - right - beta))
        lo += step * log_lower(a) / (1 - left)
        hi += step * log_upper(b) / (1 - right)
    return lo * (1 - 2 * (1 - z) ** m / z), hi * (1 + (1 - z) ** m)


def main():
    cofactor_level = F(5, 8)
    # Single-prime upper sieve. f_m(t) <= t throughout the marked interval.
    marked_positive_upper = 2 * log_upper((cofactor_level - z) / (cofactor_level - v))
    assert marked_positive_upper < F(105, 1000)

    # Continuum mean on products with every prime factor above x^v.
    rough_lower = Buchstab(OMEGA_MESH).omega(1 / v, 1 / v)[0] / v
    count_four_upper = (1 - 4 * v) ** 3 / (144 * v**3 * (1 - 3 * v))
    quartet_credit_upper = (1 + 3 - 12 * v) * count_four_upper
    no_mark_lower = rough_lower - 1 + 2 * log_lower(2 * (1 - v)) - quartet_credit_upper

    # True rank-two marked sites have just one mark. Their local high sum equals f_m(t).
    one_positive_lower = (1 - (1 - z) ** m) * log_lower((1 - z) / (1 - v))

    # Each unordered marked pair gives its remaining cofactor exponent s in [1-2v,1-2z].
    # Charge the additional four-factor debit only to semiprime cofactors.
    pair_measure = log_upper(v / z) ** 2 / 2
    all_pairs_upper = F(342, 100) * pair_measure
    two_prime_partner_upper = log_upper((1 - 2 * z) / z - 1) / (1 - 2 * v)
    quartet_pairs_upper = two_prime_partner_upper * pair_measure
    mark_weight_upper = 1 + v + v * (1 - z) ** m
    multiple_credit_upper = (
        2 * mark_weight_upper - 1
    ) * all_pairs_upper + 2 * quartet_pairs_upper
    partial_score_lower = no_mark_lower + one_positive_lower - multiple_credit_upper
    budget_upper = F(2796125, 10**6)
    assert no_mark_lower > F("2.85")
    assert multiple_credit_upper < F(".072")
    assert partial_score_lower - budget_upper > F(".018")
    # Exactly one marked prime in a triple, hence the other two primes exceed x^v.
    triple_credit_lower = (
        (v - z) * (1 - 2 * (1 - z) ** m / z) * log_lower((1 - 2 * v) / v) / (1 - z)
    )
    high_mean_lower = F("2.766409")  # outward lower endpoint of the B1_62 certificate
    omitted_triples_lower = high_mean_lower + triple_credit_lower
    assert omitted_triples_lower > budget_upper + F(".003")
    three_eighths = triple_band(F(3, 8))
    wider = triple_band(F(39, 100))
    assert three_eighths[1] < F(".03") < wider[0]
    for name, value in [
        ("triple credit with middle prime through 3/8, mean upper", three_eighths[1]),
        ("triple credit with middle prime through .39, mean lower", wider[0]),
        ("single-mark triple mean lower", triple_credit_lower),
        (
            "high score when just these triples are omitted, mean lower",
            omitted_triples_lower,
        ),
        ("pointwise marked positive upper", marked_positive_upper),
        ("no-mark mean lower", no_mark_lower),
        ("marked semiprime mean lower", one_positive_lower),
        ("multi-mark credit mean upper", multiple_credit_upper),
        ("score omitting one-mark negatives, mean lower", partial_score_lower),
        (
            "necessary one-mark credit at this mean, lower",
            partial_score_lower - budget_upper,
        ),
    ]:
        print(name, float(value))


if __name__ == "__main__":
    main()
