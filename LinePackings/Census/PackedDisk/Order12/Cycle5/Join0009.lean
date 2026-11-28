module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0036
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0037
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0038
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0039
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0008

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a1440 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0036.g1440 ⟨trivial, trivial, a1439, trivial⟩

theorem a1441 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 254 Block0036.g1441 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a1440, trivial⟩

theorem a1442 : GoodAt (mkPar 12 5) tab12 [0, 7, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 5 Block0036.g1442 ⟨a1441, a1437, trivial, a1432, trivial, trivial⟩

theorem a1443 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0036.g1443 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1444 : GoodAt (mkPar 12 5) tab12 [5, 7, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0036.g1444 ⟨trivial, a1443, trivial⟩

theorem a1445 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0036.g1445 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1446 : GoodAt (mkPar 12 5) tab12 [0, 2, 6, 7, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0036.g1446 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1447 : GoodAt (mkPar 12 5) tab12 [2, 6, 7, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0036.g1447 ⟨trivial, a1446, trivial⟩

theorem a1448 : GoodAt (mkPar 12 5) tab12 [6, 7, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0036.g1448 ⟨trivial, a1447, trivial, a1445, trivial⟩

theorem a1449 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 8, 7, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0036.g1449 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1450 : GoodAt (mkPar 12 5) tab12 [1, 0, 8, 7, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0036.g1450 ⟨trivial, trivial, a1449, trivial⟩

theorem a1451 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 8, 7, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0036.g1451 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1452 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 8, 7, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0036.g1452 ⟨trivial, a1451, trivial⟩

theorem a1453 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 8, 7, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0036.g1453 ⟨trivial, a1452, trivial⟩

theorem a1454 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 7, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0036.g1454 ⟨trivial, a1453, trivial⟩

theorem a1455 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 7, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0036.g1455 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1456 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0036.g1456 ⟨a1455, a1454, a1450, trivial, trivial⟩

theorem a1457 : GoodAt (mkPar 12 5) tab12 [8, 7, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0036.g1457 ⟨trivial, a1456, trivial⟩

theorem a1458 : GoodAt (mkPar 12 5) tab12 [0, 9, 7, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0036.g1458 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1459 : GoodAt (mkPar 12 5) tab12 [9, 7, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 510 Block0036.g1459 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a1458, trivial⟩

theorem a1460 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 10 158 Block0036.g1460 ⟨a1459, a1457, trivial, a1448, a1444, trivial, trivial, trivial, trivial, a1442, trivial⟩

theorem a1461 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 6 Block0036.g1461 ⟨a1460, a1428, a1408, a1401, a1389, trivial, trivial, a1388, trivial⟩

theorem a1462 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0036.g1462 ⟨a1461, a1349, trivial, trivial⟩

theorem a1463 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0036.g1463 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1464 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0036.g1464 ⟨trivial, a1463, trivial⟩

theorem a1465 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0036.g1465 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1466 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 254 Block0036.g1466 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a1465, trivial⟩

theorem a1467 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0036.g1467 ⟨a1466, a1464, trivial, trivial⟩

theorem a1468 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0036.g1468 ⟨trivial, a1467, trivial⟩

theorem a1469 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0036.g1469 ⟨a1468, a1462, trivial⟩

theorem a1470 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0036.g1470 ⟨trivial, trivial, trivial, trivial⟩

theorem a1471 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0036.g1471 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1472 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 26 Block0036.g1472 ⟨trivial, trivial, a1471, trivial, a1470, trivial⟩

theorem a1473 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0036.g1473 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1474 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0036.g1474 ⟨a1473, a1472, trivial⟩

theorem a1475 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0036.g1475 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1476 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0036.g1476 ⟨trivial, a1475, trivial⟩

theorem a1477 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0036.g1477 ⟨a1476, trivial⟩

theorem a1478 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0036.g1478 ⟨trivial, a1477, trivial⟩

theorem a1479 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0036.g1479 ⟨trivial, trivial, trivial, a1478, trivial⟩

theorem a1480 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0037.g1480 ⟨trivial, a1479, trivial⟩

theorem a1481 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0037.g1481 ⟨trivial, trivial, trivial, trivial⟩

theorem a1482 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0037.g1482 ⟨a1481, trivial⟩

theorem a1483 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0037.g1483 ⟨trivial, a1482, trivial⟩

theorem a1484 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0037.g1484 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a1483, trivial⟩

theorem a1485 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0037.g1485 ⟨a1484, trivial, a1480, trivial, trivial⟩

theorem a1486 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0037.g1486 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1487 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0037.g1487 ⟨trivial, a1486, trivial⟩

theorem a1488 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0037.g1488 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1489 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0037.g1489 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1490 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0037.g1490 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1491 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0037.g1491 ⟨trivial, a1490, trivial⟩

theorem a1492 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 13 Block0037.g1492 ⟨trivial, trivial, a1491, trivial, trivial⟩

theorem a1493 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0037.g1493 ⟨trivial, a1492, trivial⟩

theorem a1494 : GoodAt (mkPar 12 5) tab12 [0, 8, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0037.g1494 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1495 : GoodAt (mkPar 12 5) tab12 [8, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 510 Block0037.g1495 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a1494, trivial⟩

theorem a1496 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 14 Block0037.g1496 ⟨a1495, a1493, a1489, a1488, a1487, trivial, trivial, trivial, a1485, trivial⟩

theorem a1497 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0037.g1497 ⟨a1496, trivial, a1474, trivial, trivial⟩

theorem a1498 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 3, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0037.g1498 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1499 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0037.g1499 ⟨a1498, trivial, trivial, trivial, trivial⟩

theorem a1500 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0037.g1500 ⟨trivial, a1499, trivial⟩

theorem a1501 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 3, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0037.g1501 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1502 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0037.g1502 ⟨a1501, a1500, trivial, trivial, trivial⟩

theorem a1503 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0037.g1503 ⟨trivial, a1502, trivial⟩

theorem a1504 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0037.g1504 ⟨trivial, a1503, trivial, trivial⟩

theorem a1505 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0037.g1505 ⟨trivial, a1504, trivial⟩

theorem a1506 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0037.g1506 ⟨trivial, trivial, trivial⟩

theorem a1507 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0037.g1507 ⟨trivial, trivial, trivial, trivial⟩

theorem a1508 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0037.g1508 ⟨trivial, trivial, trivial, trivial⟩

theorem a1509 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0037.g1509 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a1508, trivial⟩

theorem a1510 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0037.g1510 ⟨a1509, trivial, trivial, trivial⟩

theorem a1511 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0037.g1511 ⟨trivial, a1510, trivial⟩

theorem a1512 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0037.g1512 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1513 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0037.g1513 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1514 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0037.g1514 ⟨trivial, a1513, trivial⟩

theorem a1515 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 190 Block0037.g1515 ⟨trivial, a1514, trivial, trivial, trivial, trivial, trivial, a1512, trivial⟩

theorem a1516 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0037.g1516 ⟨a1515, a1511, a1507, trivial, trivial⟩

theorem a1517 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0037.g1517 ⟨trivial, a1516, trivial⟩

theorem a1518 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0037.g1518 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1519 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0037.g1519 ⟨a1518, a1517, a1506, trivial⟩

theorem a1520 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0038.g1520 ⟨trivial, trivial, trivial, trivial⟩

theorem a1521 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0038.g1521 ⟨trivial, trivial, trivial, trivial, a1520, trivial⟩

theorem a1522 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0038.g1522 ⟨trivial, trivial, trivial, trivial⟩

theorem a1523 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0038.g1523 ⟨trivial, a1522, trivial⟩

theorem a1524 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0038.g1524 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1525 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0038.g1525 ⟨a1524, a1523, a1521, trivial⟩

theorem a1526 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0038.g1526 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1527 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0038.g1527 ⟨trivial, a1526, trivial⟩

theorem a1528 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0038.g1528 ⟨trivial, a1527, trivial⟩

theorem a1529 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0038.g1529 ⟨trivial, a1528, trivial⟩

theorem a1530 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0038.g1530 ⟨trivial, trivial, trivial, a1529, trivial⟩

theorem a1531 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0038.g1531 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1532 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0038.g1532 ⟨a1531, a1530, trivial⟩

theorem a1533 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0038.g1533 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1534 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0038.g1534 ⟨trivial, trivial, trivial, a1533, trivial⟩

theorem a1535 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0038.g1535 ⟨trivial, a1534, trivial⟩

theorem a1536 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0038.g1536 ⟨trivial, trivial, a1535, trivial⟩

theorem a1537 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0038.g1537 ⟨trivial, trivial, trivial⟩

theorem a1538 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0038.g1538 ⟨trivial, a1537, trivial⟩

theorem a1539 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0038.g1539 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1540 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0038.g1540 ⟨a1539, a1538, trivial, trivial, trivial, trivial, a1536, trivial⟩

theorem a1541 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0038.g1541 ⟨a1540, a1532, trivial, trivial⟩

theorem a1542 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0038.g1542 ⟨trivial, a1541, trivial⟩

theorem a1543 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0038.g1543 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1544 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0038.g1544 ⟨trivial, a1543, trivial⟩

theorem a1545 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0038.g1545 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1546 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0038.g1546 ⟨a1545, trivial, a1544, trivial, trivial⟩

theorem a1547 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0038.g1547 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1548 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0038.g1548 ⟨trivial, trivial, a1547, trivial⟩

theorem a1549 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0038.g1549 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1550 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0038.g1550 ⟨trivial, trivial, trivial, trivial⟩

theorem a1551 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0038.g1551 ⟨trivial, trivial, trivial⟩

theorem a1552 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0038.g1552 ⟨trivial, a1551, trivial⟩

theorem a1553 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0038.g1553 ⟨trivial, a1552, trivial⟩

theorem a1554 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0038.g1554 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1555 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0038.g1555 ⟨a1554, a1553, a1550, trivial, trivial⟩

theorem a1556 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0038.g1556 ⟨trivial, a1555, trivial⟩

theorem a1557 : GoodAt (mkPar 12 5) tab12 [8, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 10 1023 Block0038.g1557 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1558 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 78 Block0038.g1558 ⟨a1557, a1556, trivial, a1549, a1548, trivial, trivial, trivial, a1546, trivial⟩

theorem a1559 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0038.g1559 ⟨a1558, a1542, a1525, trivial, trivial⟩

theorem a1560 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0039.g1560 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1561 : GoodAt (mkPar 12 5) tab12 [1, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0039.g1561 ⟨trivial, a1560, trivial⟩

theorem a1562 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0039.g1562 ⟨a1561, a1559, trivial⟩

theorem a1563 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0039.g1563 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1564 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0039.g1564 ⟨trivial, trivial, a1563, trivial⟩

theorem a1565 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0039.g1565 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1566 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0039.g1566 ⟨trivial, a1565, trivial⟩

theorem a1567 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 13 Block0039.g1567 ⟨trivial, trivial, a1566, trivial, trivial⟩

theorem a1568 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0039.g1568 ⟨trivial, a1567, trivial⟩

theorem a1569 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0039.g1569 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1570 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 5 Block0039.g1570 ⟨a1569, a1568, trivial, a1564, trivial, trivial⟩

theorem a1571 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0039.g1571 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1572 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0039.g1572 ⟨trivial, a1571, trivial⟩

theorem a1573 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0039.g1573 ⟨trivial, a1572, trivial, trivial⟩

theorem a1574 : GoodAt (mkPar 12 5) tab12 [5, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0039.g1574 ⟨trivial, a1573, trivial⟩

theorem a1575 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0039.g1575 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1576 : GoodAt (mkPar 12 5) tab12 [1, 6, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0039.g1576 ⟨trivial, a1575, trivial⟩

theorem a1577 : GoodAt (mkPar 12 5) tab12 [6, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0039.g1577 ⟨trivial, a1576, trivial, trivial⟩

theorem a1578 : GoodAt (mkPar 12 5) tab12 [1, 0, 8, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0039.g1578 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1579 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 8, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0039.g1579 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1580 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 8, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0039.g1580 ⟨trivial, a1579, trivial⟩

theorem a1581 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 8, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0039.g1581 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1582 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 8, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0039.g1582 ⟨a1581, trivial, a1580, trivial, trivial⟩

theorem a1583 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0039.g1583 ⟨trivial, a1582, trivial⟩

theorem a1584 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0039.g1584 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1585 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 5 Block0039.g1585 ⟨a1584, a1583, trivial, a1578, trivial, trivial⟩

theorem a1586 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0039.g1586 ⟨trivial, a1585, trivial⟩

theorem a1587 : GoodAt (mkPar 12 5) tab12 [9, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0039.g1587 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1588 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 10 158 Block0039.g1588 ⟨a1587, a1586, trivial, a1577, a1574, trivial, trivial, trivial, trivial, a1570, trivial⟩

theorem a1589 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 38 Block0039.g1589 ⟨a1588, a1562, trivial, a1519, a1505, trivial, trivial, a1497, trivial⟩

theorem a1590 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0039.g1590 ⟨a1589, a1469, a1310, trivial, trivial⟩

theorem a1591 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0039.g1591 ⟨trivial, trivial, trivial, trivial⟩

theorem a1592 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0039.g1592 ⟨trivial, a1591, trivial⟩

theorem a1593 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0039.g1593 ⟨a1592, trivial⟩

theorem a1594 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0039.g1594 ⟨trivial, trivial, trivial, trivial⟩

theorem a1595 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0039.g1595 ⟨trivial, a1594, trivial⟩

theorem a1596 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0039.g1596 ⟨trivial, a1595, trivial, trivial⟩

theorem a1597 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0039.g1597 ⟨a1596, a1593, trivial⟩

theorem a1598 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0039.g1598 ⟨trivial, trivial, trivial⟩

theorem a1599 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0039.g1599 ⟨trivial, a1598, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
