import Andrica.Verified
import Andrica.PrattTree
import Andrica.ZeroCancellation
import Andrica.Counterexample

/-!
# Task `T56` — Two-Million (`2,000,000`) Contiguous Sparse Prime Ladder & Upgraded Endgame Gateways

Isolated Neon proof task (`Andrica/Tasks/T56_Verified2M.lean`).
Read `research/mathlib_kb/17_wave14_cubic_sparsity_maxsmoothdiv_2m.md`,
`Andrica/Verified.lean`, `Andrica/PrattTree.lean`, `Andrica/ZeroCancellation.lean`, and
`Andrica/Counterexample.lean` first!

Extends our kernel-verified (`proved`, **zero `native_decide`**) contiguous sparse prime ladder from
`1,001,003` (`Andrica/Verified.lean`) to **`2,000,381`**, certifying `AndricaAt n` for all **`148,933`
primes below `2,000,000`** in `416` additional rungs across `8` shallow `52`-rung chunks using
`andricaAt_below_step` + `(by pratt_prime)` + `(by norm_num1)`!

Pre-verified `52`-rung descending chunk lists (`1001003 → 2000381`):
- Chunk 1 (`1001003 → 1107167`): `[1105067, 1102979, 1100887, 1098791, 1096703, 1094629, 1092541, 1090493, 1088431, 1086347, 1084267, 1082197, 1080119, 1078043, 1075973, 1073921, 1071871, 1069811, 1067749, 1065689, 1063627, 1061573, 1059517, 1057477, 1055429, 1053383, 1051333, 1049297, 1047283, 1045241, 1043221, 1041203, 1039169, 1037137, 1035107, 1033079, 1031057, 1029037, 1027067, 1025047, 1023037, 1021019, 1019023, 1017011, 1015009, 1013003, 1010993, 1008991, 1006991, 1004987, 1003003, 1001003]`
- Chunk 2 (`1107167 → 1218653`): `[1216459, 1214261, 1212061, 1209889, 1207727, 1205549, 1203361, 1201183, 1198999, 1196843, 1194667, 1192483, 1190311, 1188151, 1185979, 1183813, 1181647, 1179499, 1177331, 1175173, 1173013, 1170863, 1168721, 1166579, 1164433, 1162279, 1160129, 1157977, 1155829, 1153687, 1151569, 1149427, 1147301, 1145173, 1143049, 1140913, 1138793, 1136669, 1134559, 1132447, 1130321, 1128209, 1126093, 1123999, 1121899, 1119793, 1117679, 1115567, 1113461, 1111361, 1109257, 1107167]`
- Chunk 3 (`1218653 → 1335461`): `[1333169, 1330873, 1328603, 1326307, 1324007, 1321711, 1319419, 1317131, 1314853, 1312567, 1310279, 1307993, 1305709, 1303427, 1301149, 1298887, 1296613, 1294339, 1292069, 1289803, 1287553, 1285301, 1283063, 1280803, 1278551, 1276313, 1274089, 1271849, 1269643, 1267429, 1265197, 1262957, 1260719, 1258483, 1256243, 1254023, 1251791, 1249559, 1247329, 1245121, 1242893, 1240669, 1238459, 1236259, 1234049, 1231843, 1229633, 1227431, 1225223, 1223039, 1220839, 1218653]`
- Chunk 4 (`1335461 → 1457663`): `[1455263, 1452863, 1450469, 1448063, 1445671, 1443271, 1440889, 1438501, 1436111, 1433723, 1431337, 1428953, 1426567, 1424191, 1421813, 1419469, 1417093, 1414741, 1412413, 1410043, 1407671, 1405309, 1402943, 1400587, 1398227, 1395883, 1393523, 1391189, 1388837, 1386491, 1384139, 1381819, 1379473, 1377127, 1374787, 1372471, 1370143, 1367831, 1365503, 1363189, 1360861, 1358537, 1356227, 1353901, 1351589, 1349287, 1346987, 1344671, 1342361, 1340047, 1337753, 1335461]`
- Chunk 5 (`1457663 → 1585219`): `[1582709, 1580213, 1577729, 1575239, 1572731, 1570229, 1567729, 1565251, 1562753, 1560263, 1557769, 1555291, 1552807, 1550327, 1547857, 1545391, 1542917, 1540447, 1537969, 1535507, 1533041, 1530569, 1528103, 1525639, 1523177, 1520723, 1518281, 1515847, 1513417, 1510967, 1508531, 1506103, 1503661, 1501229, 1498801, 1496359, 1493929, 1491509, 1489069, 1486637, 1484207, 1481773, 1479343, 1476949, 1474523, 1472117, 1469693, 1467283, 1464863, 1462477, 1460077, 1457663]`
- Chunk 6 (`1585219 → 1718219`): `[1715627, 1713043, 1710439, 1707851, 1705247, 1702643, 1700053, 1697453, 1694851, 1692253, 1689661, 1687087, 1684511, 1681931, 1679351, 1676767, 1674181, 1671599, 1669027, 1666447, 1663891, 1661333, 1658759, 1656209, 1653643, 1651093, 1648531, 1645979, 1643423, 1640869, 1638311, 1635761, 1633211, 1630669, 1628131, 1625587, 1623059, 1620523, 1617989, 1615447, 1612913, 1610387, 1607873, 1605349, 1602851, 1600321, 1597793, 1595273, 1592761, 1590247, 1587737, 1585219]`
- Chunk 7 (`1718219 → 1856599`): `[1853879, 1851173, 1848467, 1845769, 1843063, 1840351, 1837663, 1834967, 1832261, 1829563, 1826863, 1824169, 1821487, 1818799, 1816121, 1813429, 1810751, 1808077, 1805393, 1802719, 1800047, 1797379, 1794719, 1792051, 1789391, 1786721, 1784053, 1781407, 1778759, 1776097, 1773439, 1770799, 1768157, 1765507, 1762853, 1760233, 1757597, 1754953, 1752307, 1749673, 1747033, 1744397, 1741781, 1739147, 1736531, 1733917, 1731287, 1728659, 1726037, 1723417, 1720799, 1718219]`
- Chunk 8 (`1856599 → 2000381`): `[1997557, 1994743, 1991921, 1989107, 1986293, 1983479, 1980673, 1977863, 1975067, 1972259, 1969459, 1966681, 1963889, 1961107, 1958317, 1955521, 1952729, 1949939, 1947151, 1944389, 1941607, 1938829, 1936063, 1933289, 1930517, 1927741, 1924973, 1922233, 1919479, 1916731, 1913969, 1911211, 1908449, 1905689, 1902931, 1900181, 1897429, 1894691, 1891969, 1889221, 1886513, 1883773, 1881083, 1878353, 1875619, 1872889, 1870163, 1867469, 1864739, 1862033, 1859323, 1856599]`

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

private theorem andricaAt_of_nthPrime_lt_1027067 {n : ℕ} (hn : nthPrime n < 1027067) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [1025047, 1023037, 1021019, 1019023, 1017011, 1015009, 1013003, 1010993, 1008991, 1006991, 1004987, 1003003, 1001003] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_1001003

private theorem andricaAt_of_nthPrime_lt_1053383 {n : ℕ} (hn : nthPrime n < 1053383) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [1051333, 1049297, 1047283, 1045241, 1043221, 1041203, 1039169, 1037137, 1035107, 1033079, 1031057, 1029037, 1027067] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_1027067

private theorem andricaAt_of_nthPrime_lt_1080119 {n : ℕ} (hn : nthPrime n < 1080119) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [1078043, 1075973, 1073921, 1071871, 1069811, 1067749, 1065689, 1063627, 1061573, 1059517, 1057477, 1055429, 1053383] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_1053383

theorem andricaAt_of_nthPrime_lt_1107167 {n : ℕ} (hn : nthPrime n < 1107167) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [1105067, 1102979, 1100887, 1098791, 1096703, 1094629, 1092541, 1090493, 1088431, 1086347, 1084267, 1082197, 1080119] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_1080119

private theorem andricaAt_of_nthPrime_lt_1134559 {n : ℕ} (hn : nthPrime n < 1134559) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [1132447, 1130321, 1128209, 1126093, 1123999, 1121899, 1119793, 1117679, 1115567, 1113461, 1111361, 1109257, 1107167] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_1107167

private theorem andricaAt_of_nthPrime_lt_1162279 {n : ℕ} (hn : nthPrime n < 1162279) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [1160129, 1157977, 1155829, 1153687, 1151569, 1149427, 1147301, 1145173, 1143049, 1140913, 1138793, 1136669, 1134559] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_1134559

private theorem andricaAt_of_nthPrime_lt_1190311 {n : ℕ} (hn : nthPrime n < 1190311) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [1188151, 1185979, 1183813, 1181647, 1179499, 1177331, 1175173, 1173013, 1170863, 1168721, 1166579, 1164433, 1162279] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_1162279

theorem andricaAt_of_nthPrime_lt_1218653 {n : ℕ} (hn : nthPrime n < 1218653) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [1216459, 1214261, 1212061, 1209889, 1207727, 1205549, 1203361, 1201183, 1198999, 1196843, 1194667, 1192483, 1190311] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_1190311

private theorem andricaAt_of_nthPrime_lt_1247329 {n : ℕ} (hn : nthPrime n < 1247329) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [1245121, 1242893, 1240669, 1238459, 1236259, 1234049, 1231843, 1229633, 1227431, 1225223, 1223039, 1220839, 1218653] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_1218653

private theorem andricaAt_of_nthPrime_lt_1276313 {n : ℕ} (hn : nthPrime n < 1276313) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [1274089, 1271849, 1269643, 1267429, 1265197, 1262957, 1260719, 1258483, 1256243, 1254023, 1251791, 1249559, 1247329] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_1247329

private theorem andricaAt_of_nthPrime_lt_1305709 {n : ℕ} (hn : nthPrime n < 1305709) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [1303427, 1301149, 1298887, 1296613, 1294339, 1292069, 1289803, 1287553, 1285301, 1283063, 1280803, 1278551, 1276313] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_1276313

theorem andricaAt_of_nthPrime_lt_1335461 {n : ℕ} (hn : nthPrime n < 1335461) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [1333169, 1330873, 1328603, 1326307, 1324007, 1321711, 1319419, 1317131, 1314853, 1312567, 1310279, 1307993, 1305709] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_1305709

private theorem andricaAt_of_nthPrime_lt_1365503 {n : ℕ} (hn : nthPrime n < 1365503) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [1363189, 1360861, 1358537, 1356227, 1353901, 1351589, 1349287, 1346987, 1344671, 1342361, 1340047, 1337753, 1335461] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_1335461

private theorem andricaAt_of_nthPrime_lt_1395883 {n : ℕ} (hn : nthPrime n < 1395883) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [1393523, 1391189, 1388837, 1386491, 1384139, 1381819, 1379473, 1377127, 1374787, 1372471, 1370143, 1367831, 1365503] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_1365503

private theorem andricaAt_of_nthPrime_lt_1426567 {n : ℕ} (hn : nthPrime n < 1426567) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [1424191, 1421813, 1419469, 1417093, 1414741, 1412413, 1410043, 1407671, 1405309, 1402943, 1400587, 1398227, 1395883] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_1395883

theorem andricaAt_of_nthPrime_lt_1457663 {n : ℕ} (hn : nthPrime n < 1457663) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [1455263, 1452863, 1450469, 1448063, 1445671, 1443271, 1440889, 1438501, 1436111, 1433723, 1431337, 1428953, 1426567] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_1426567

private theorem andricaAt_of_nthPrime_lt_1489069 {n : ℕ} (hn : nthPrime n < 1489069) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [1486637, 1484207, 1481773, 1479343, 1476949, 1474523, 1472117, 1469693, 1467283, 1464863, 1462477, 1460077, 1457663] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_1457663

private theorem andricaAt_of_nthPrime_lt_1520723 {n : ℕ} (hn : nthPrime n < 1520723) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [1518281, 1515847, 1513417, 1510967, 1508531, 1506103, 1503661, 1501229, 1498801, 1496359, 1493929, 1491509, 1489069] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_1489069

private theorem andricaAt_of_nthPrime_lt_1552807 {n : ℕ} (hn : nthPrime n < 1552807) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [1550327, 1547857, 1545391, 1542917, 1540447, 1537969, 1535507, 1533041, 1530569, 1528103, 1525639, 1523177, 1520723] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_1520723

theorem andricaAt_of_nthPrime_lt_1585219 {n : ℕ} (hn : nthPrime n < 1585219) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [1582709, 1580213, 1577729, 1575239, 1572731, 1570229, 1567729, 1565251, 1562753, 1560263, 1557769, 1555291, 1552807] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_1552807

private theorem andricaAt_of_nthPrime_lt_1617989 {n : ℕ} (hn : nthPrime n < 1617989) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [1615447, 1612913, 1610387, 1607873, 1605349, 1602851, 1600321, 1597793, 1595273, 1592761, 1590247, 1587737, 1585219] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_1585219

private theorem andricaAt_of_nthPrime_lt_1651093 {n : ℕ} (hn : nthPrime n < 1651093) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [1648531, 1645979, 1643423, 1640869, 1638311, 1635761, 1633211, 1630669, 1628131, 1625587, 1623059, 1620523, 1617989] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_1617989

private theorem andricaAt_of_nthPrime_lt_1684511 {n : ℕ} (hn : nthPrime n < 1684511) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [1681931, 1679351, 1676767, 1674181, 1671599, 1669027, 1666447, 1663891, 1661333, 1658759, 1656209, 1653643, 1651093] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_1651093

theorem andricaAt_of_nthPrime_lt_1718219 {n : ℕ} (hn : nthPrime n < 1718219) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [1715627, 1713043, 1710439, 1707851, 1705247, 1702643, 1700053, 1697453, 1694851, 1692253, 1689661, 1687087, 1684511] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_1684511

private theorem andricaAt_of_nthPrime_lt_1752307 {n : ℕ} (hn : nthPrime n < 1752307) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [1749673, 1747033, 1744397, 1741781, 1739147, 1736531, 1733917, 1731287, 1728659, 1726037, 1723417, 1720799, 1718219] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_1718219

private theorem andricaAt_of_nthPrime_lt_1786721 {n : ℕ} (hn : nthPrime n < 1786721) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [1784053, 1781407, 1778759, 1776097, 1773439, 1770799, 1768157, 1765507, 1762853, 1760233, 1757597, 1754953, 1752307] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_1752307

private theorem andricaAt_of_nthPrime_lt_1821487 {n : ℕ} (hn : nthPrime n < 1821487) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [1818799, 1816121, 1813429, 1810751, 1808077, 1805393, 1802719, 1800047, 1797379, 1794719, 1792051, 1789391, 1786721] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_1786721

theorem andricaAt_of_nthPrime_lt_1856599 {n : ℕ} (hn : nthPrime n < 1856599) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [1853879, 1851173, 1848467, 1845769, 1843063, 1840351, 1837663, 1834967, 1832261, 1829563, 1826863, 1824169, 1821487] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_1821487

private theorem andricaAt_of_nthPrime_lt_1891969 {n : ℕ} (hn : nthPrime n < 1891969) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [1889221, 1886513, 1883773, 1881083, 1878353, 1875619, 1872889, 1870163, 1867469, 1864739, 1862033, 1859323, 1856599] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_1856599

private theorem andricaAt_of_nthPrime_lt_1927741 {n : ℕ} (hn : nthPrime n < 1927741) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [1924973, 1922233, 1919479, 1916731, 1913969, 1911211, 1908449, 1905689, 1902931, 1900181, 1897429, 1894691, 1891969] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_1891969

private theorem andricaAt_of_nthPrime_lt_1963889 {n : ℕ} (hn : nthPrime n < 1963889) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [1961107, 1958317, 1955521, 1952729, 1949939, 1947151, 1944389, 1941607, 1938829, 1936063, 1933289, 1930517, 1927741] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_1927741

theorem andricaAt_of_nthPrime_lt_2000381 {n : ℕ} (hn : nthPrime n < 2000381) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [1997557, 1994743, 1991921, 1989107, 1986293, 1983479, 1980673, 1977863, 1975067, 1972259, 1969459, 1966681, 1963889] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_1963889

/-- **T56.1 (Two-Million `2,000,000` Contiguous Ladder Milestone)**: Kernel-verified (`proved`,
zero `native_decide`) Sparse Prime Ladder certifying `AndricaAt n` for every prime
`nthPrime n < 2000000` (covering all `148,933` primes below two million in `1,432` total rungs). -/
theorem andricaAt_of_nthPrime_lt_2000000 {n : ℕ} (hn : nthPrime n < 2000000) :
    AndricaAt n :=
  andricaAt_of_nthPrime_lt_2000381 (by omega)

/-- **T56.2 (Exact Critical-Line Oscillation Equivalence Above `2,000,000`)**: Two-million upgrade
combining `andricaAt_iff_shortIntervalThetaOscillation_lt` with `andricaAt_of_nthPrime_lt_2000000`. -/
theorem andricaConjecture_iff_theta_oscillation_ge_2000k :
    AndricaConjecture ↔
      ∀ n : ℕ, 2000000 ≤ nthPrime n →
        shortIntervalThetaOscillation (nthPrime n : ℝ)
            (2 * Real.sqrt (nthPrime n : ℝ) + 1) <
          2 + 1 / Real.sqrt (nthPrime n : ℝ) := by
  constructor
  · intro h n _
    exact (andricaAt_iff_shortIntervalThetaOscillation_lt n).mp (h n)
  · intro h n
    rcases lt_or_ge (nthPrime n) 2000000 with hlt | hge
    · exact andricaAt_of_nthPrime_lt_2000000 hlt
    · exact (andricaAt_iff_shortIntervalThetaOscillation_lt n).mpr (h n hge)

/-- **T56.3 (Binomial Smoothness Reformulation of Full `AndricaConjecture` Above `2,000,000`)**:
Two-million upgrade combining `andricaAt_iff_exists_prime_dvd_andricaBinom` with
`andricaAt_of_nthPrime_lt_2000000`. -/
theorem andricaConjecture_iff_binomial_roughness_ge_2000k :
    AndricaConjecture ↔
      ∀ n : ℕ, 2000000 ≤ nthPrime n →
        ∃ q : ℕ, Nat.Prime q ∧ nthPrime n < q ∧ q ∣ andricaBinom n := by
  constructor
  · intro h n hn
    exact (andricaAt_iff_exists_prime_dvd_andricaBinom (by omega)).mp (h n)
  · intro h n
    by_cases hlt : nthPrime n < 2000000
    · exact andricaAt_of_nthPrime_lt_2000000 hlt
    · exact (andricaAt_iff_exists_prime_dvd_andricaBinom (by omega)).mpr (h n (by omega))

end Andrica
