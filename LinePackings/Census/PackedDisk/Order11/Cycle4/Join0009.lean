module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0036
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0037
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0038
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0039
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0006
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0007
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0008

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a1440 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 6, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0036.g1440 ⟨trivial, trivial, trivial, trivial⟩

theorem a1441 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 6, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0036.g1441 ⟨trivial, a1440, trivial⟩

theorem a1442 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 6, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0036.g1442 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1443 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 7 Block0036.g1443 ⟨a1442, a1441, trivial, trivial, trivial, trivial⟩

theorem a1444 : GoodAt (mkPar 11 4) tab11 [6, 6, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0036.g1444 ⟨trivial, a1443, trivial⟩

theorem a1445 : GoodAt (mkPar 11 4) tab11 [7, 6, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0036.g1445 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1446 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 46 Block0036.g1446 ⟨a1445, a1444, trivial, a1439, trivial, trivial, trivial, a1438, trivial⟩

theorem a1447 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 2 Block0036.g1447 ⟨a1446, a1434, a1418, a1416, a1408, trivial, a1406, trivial⟩

theorem a1448 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0036.g1448 ⟨a1447, a1398, a1320, trivial, trivial⟩

theorem a1449 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 1, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0036.g1449 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1450 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0036.g1450 ⟨a1449, trivial, trivial, trivial⟩

theorem a1451 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0036.g1451 ⟨trivial, a1450, trivial⟩

theorem a1452 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0036.g1452 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1453 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0036.g1453 ⟨a1452, a1451, trivial, trivial, trivial⟩

theorem a1454 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0036.g1454 ⟨trivial, a1453, trivial⟩

theorem a1455 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0036.g1455 ⟨a1454, a1448, trivial⟩

theorem a1456 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0036.g1456 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1457 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0036.g1457 ⟨trivial, trivial, a1456, trivial⟩

theorem a1458 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0036.g1458 ⟨trivial, trivial, trivial, trivial⟩

theorem a1459 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0036.g1459 ⟨trivial, a1458, trivial, trivial⟩

theorem a1460 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 2, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0036.g1460 ⟨trivial, trivial, trivial, trivial⟩

theorem a1461 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 2, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0036.g1461 ⟨trivial, a1460, trivial⟩

theorem a1462 : GoodAt (mkPar 11 4) tab11 [7, 2, 0, 2, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0036.g1462 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1463 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 62 Block0036.g1463 ⟨a1462, a1461, trivial, trivial, trivial, trivial, trivial, a1459, trivial⟩

theorem a1464 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0036.g1464 ⟨a1463, trivial, trivial, trivial⟩

theorem a1465 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0036.g1465 ⟨trivial, a1464, trivial⟩

theorem a1466 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0036.g1466 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1467 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0036.g1467 ⟨a1466, trivial, trivial, trivial⟩

theorem a1468 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0036.g1468 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1469 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0036.g1469 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1470 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0036.g1470 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1471 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0036.g1471 ⟨trivial, a1470, trivial⟩

theorem a1472 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0036.g1472 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1473 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 38 Block0036.g1473 ⟨a1472, a1471, trivial, a1469, a1468, trivial, trivial, a1467, trivial⟩

theorem a1474 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0036.g1474 ⟨a1473, a1465, a1457, trivial, trivial⟩

theorem a1475 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0036.g1475 ⟨trivial, trivial, trivial, trivial⟩

theorem a1476 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0036.g1476 ⟨trivial, trivial, a1475, trivial⟩

theorem a1477 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0036.g1477 ⟨trivial, trivial, trivial, trivial⟩

theorem a1478 : GoodAt (mkPar 11 4) tab11 [1, 3, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0036.g1478 ⟨trivial, a1477, trivial⟩

theorem a1479 : GoodAt (mkPar 11 4) tab11 [3, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0036.g1479 ⟨trivial, a1478, a1476, trivial⟩

theorem a1480 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 4, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0037.g1480 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1481 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0037.g1481 ⟨a1480, trivial, trivial, trivial⟩

theorem a1482 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0037.g1482 ⟨trivial, a1481, trivial⟩

theorem a1483 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0037.g1483 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1484 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0037.g1484 ⟨a1483, a1482, trivial, trivial, trivial⟩

theorem a1485 : GoodAt (mkPar 11 4) tab11 [2, 4, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0037.g1485 ⟨trivial, trivial, trivial, trivial⟩

theorem a1486 : GoodAt (mkPar 11 4) tab11 [4, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0037.g1486 ⟨a1485, trivial, a1484, trivial⟩

theorem a1487 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0037.g1487 ⟨trivial, trivial, trivial, trivial⟩

theorem a1488 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0037.g1488 ⟨trivial, trivial, a1487, trivial⟩

theorem a1489 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0037.g1489 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1490 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0037.g1490 ⟨a1489, trivial, trivial, trivial⟩

theorem a1491 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0037.g1491 ⟨trivial, trivial, a1490, trivial⟩

theorem a1492 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0037.g1492 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1493 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0037.g1493 ⟨trivial, trivial, trivial, trivial⟩

theorem a1494 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 3, 0, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0037.g1494 ⟨trivial, trivial, trivial, trivial⟩

theorem a1495 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 3, 0, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0037.g1495 ⟨trivial, a1494, trivial⟩

theorem a1496 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0037.g1496 ⟨trivial, a1495, a1493, trivial⟩

theorem a1497 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 3, 0, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0037.g1497 ⟨trivial, trivial, trivial, trivial⟩

theorem a1498 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 0, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0037.g1498 ⟨trivial, a1497, trivial, trivial⟩

theorem a1499 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 3, 0, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0037.g1499 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1500 : GoodAt (mkPar 11 4) tab11 [1, 5, 3, 0, 3, 0, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0037.g1500 ⟨trivial, trivial, trivial⟩

theorem a1501 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 3, 0, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0037.g1501 ⟨trivial, a1500, trivial, trivial⟩

theorem a1502 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 0, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0037.g1502 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1503 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 0, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0037.g1503 ⟨trivial, a1502, trivial⟩

theorem a1504 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 3, 0, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0037.g1504 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1505 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 22 Block0037.g1505 ⟨a1504, a1503, a1501, trivial, a1499, trivial, trivial, a1498, trivial⟩

theorem a1506 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0037.g1506 ⟨a1505, a1496, a1492, trivial, trivial⟩

theorem a1507 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0037.g1507 ⟨trivial, a1506, trivial⟩

theorem a1508 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 0, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0037.g1508 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1509 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0037.g1509 ⟨a1508, trivial, trivial, trivial, trivial⟩

theorem a1510 : GoodAt (mkPar 11 4) tab11 [3, 4, 0, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0037.g1510 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1511 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 4, 0, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0037.g1511 ⟨trivial, trivial, trivial, trivial⟩

theorem a1512 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 4, 0, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0037.g1512 ⟨trivial, a1511, trivial⟩

theorem a1513 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 4, 0, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0037.g1513 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1514 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 7 Block0037.g1514 ⟨a1513, a1512, trivial, trivial, trivial, trivial⟩

theorem a1515 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0037.g1515 ⟨trivial, a1514, trivial⟩

theorem a1516 : GoodAt (mkPar 11 4) tab11 [7, 4, 0, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0037.g1516 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1517 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 54 Block0037.g1517 ⟨a1516, a1515, trivial, trivial, a1510, trivial, trivial, a1509, trivial⟩

theorem a1518 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 1 Block0037.g1518 ⟨a1517, a1507, a1491, a1488, trivial, trivial⟩

theorem a1519 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0037.g1519 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1520 : GoodAt (mkPar 11 4) tab11 [1, 5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0038.g1520 ⟨trivial, a1519, trivial⟩

theorem a1521 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0038.g1521 ⟨a1520, a1518, trivial⟩

theorem a1522 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 6, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0038.g1522 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1523 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0038.g1523 ⟨a1522, trivial, trivial, trivial, trivial⟩

theorem a1524 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0038.g1524 ⟨trivial, a1523, trivial⟩

theorem a1525 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0038.g1525 ⟨trivial, a1524, trivial, trivial, trivial, trivial⟩

theorem a1526 : GoodAt (mkPar 11 4) tab11 [3, 6, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0038.g1526 ⟨trivial, trivial, trivial, trivial⟩

theorem a1527 : GoodAt (mkPar 11 4) tab11 [0, 4, 6, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0038.g1527 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1528 : GoodAt (mkPar 11 4) tab11 [4, 6, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0038.g1528 ⟨trivial, trivial, a1527, trivial⟩

theorem a1529 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 0, 5, 6, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0038.g1529 ⟨trivial, trivial, trivial, trivial⟩

theorem a1530 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 0, 5, 6, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0038.g1530 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1531 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 6, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 7 Block0038.g1531 ⟨a1530, a1529, trivial, trivial, trivial, trivial⟩

theorem a1532 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 6, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0038.g1532 ⟨trivial, a1531, trivial⟩

theorem a1533 : GoodAt (mkPar 11 4) tab11 [5, 0, 5, 6, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0038.g1533 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1534 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 15 Block0038.g1534 ⟨a1533, a1532, trivial, trivial, trivial, trivial, trivial⟩

theorem a1535 : GoodAt (mkPar 11 4) tab11 [5, 6, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0038.g1535 ⟨trivial, a1534, trivial⟩

theorem a1536 : GoodAt (mkPar 11 4) tab11 [6, 6, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0038.g1536 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1537 : GoodAt (mkPar 11 4) tab11 [6, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0038.g1537 ⟨a1536, a1535, a1528, a1526, trivial, trivial, a1525, trivial⟩

theorem a1538 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0038.g1538 ⟨a1537, a1521, a1486, a1479, trivial, trivial, a1474, trivial⟩

theorem a1539 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 2 Block0038.g1539 ⟨a1538, a1455, a1317, trivial, a1310, trivial⟩

theorem a1540 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0038.g1540 ⟨a1539, a1233, a1052, trivial⟩

theorem a1541 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0038.g1541 ⟨trivial, trivial, trivial⟩

theorem a1542 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0038.g1542 ⟨trivial, a1541, trivial⟩

theorem a1543 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0038.g1543 ⟨trivial, trivial, trivial, trivial⟩

theorem a1544 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0038.g1544 ⟨trivial, trivial, trivial⟩

theorem a1545 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0038.g1545 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1546 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0038.g1546 ⟨a1545, a1544, trivial, trivial, a1543, trivial⟩

theorem a1547 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0038.g1547 ⟨a1546, a1542, trivial, trivial⟩

theorem a1548 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0038.g1548 ⟨trivial, trivial, trivial, trivial⟩

theorem a1549 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0038.g1549 ⟨a1548, trivial, a1547, trivial⟩

theorem a1550 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0038.g1550 ⟨trivial, trivial, trivial, trivial⟩

theorem a1551 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0038.g1551 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1552 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 14 Block0038.g1552 ⟨a1551, trivial, trivial, trivial, a1550, trivial⟩

theorem a1553 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0038.g1553 ⟨a1552, trivial, trivial, trivial⟩

theorem a1554 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0038.g1554 ⟨trivial, a1553, trivial⟩

theorem a1555 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0038.g1555 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1556 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0038.g1556 ⟨a1555, a1554, a1549, trivial⟩

theorem a1557 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0038.g1557 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1558 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0038.g1558 ⟨a1557, trivial, trivial, trivial, trivial⟩

theorem a1559 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0038.g1559 ⟨trivial, a1558, trivial⟩

theorem a1560 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0039.g1560 ⟨a1559, trivial⟩

theorem a1561 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0039.g1561 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1562 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0039.g1562 ⟨a1561, trivial, trivial, trivial⟩

theorem a1563 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 2, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0039.g1563 ⟨trivial, trivial, trivial, trivial⟩

theorem a1564 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 1, 2, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0039.g1564 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1565 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0039.g1565 ⟨a1564, trivial, a1563, trivial, trivial⟩

theorem a1566 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0039.g1566 ⟨trivial, a1565, trivial⟩

theorem a1567 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0039.g1567 ⟨trivial, a1566, a1562, trivial⟩

theorem a1568 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0039.g1568 ⟨a1567, a1560, trivial⟩

theorem a1569 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0039.g1569 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1570 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0039.g1570 ⟨trivial, trivial, trivial, a1569, trivial⟩

theorem a1571 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 2, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0039.g1571 ⟨trivial, trivial, trivial, trivial⟩

theorem a1572 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0039.g1572 ⟨trivial, a1571, trivial⟩

theorem a1573 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0039.g1573 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1574 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0039.g1574 ⟨a1573, a1572, trivial, trivial, trivial⟩

theorem a1575 : GoodAt (mkPar 11 4) tab11 [1, 2, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0039.g1575 ⟨trivial, trivial, a1574, trivial⟩

theorem a1576 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 2, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0039.g1576 ⟨trivial, trivial, trivial, trivial⟩

theorem a1577 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 2, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0039.g1577 ⟨trivial, a1576, trivial⟩

theorem a1578 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 2, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0039.g1578 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1579 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0039.g1579 ⟨a1578, a1577, trivial, trivial, trivial⟩

theorem a1580 : GoodAt (mkPar 11 4) tab11 [2, 2, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0039.g1580 ⟨trivial, a1579, trivial⟩

theorem a1581 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 9 Block0039.g1581 ⟨trivial, a1580, a1575, trivial, trivial⟩

theorem a1582 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0039.g1582 ⟨trivial, trivial, trivial, trivial⟩

theorem a1583 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0039.g1583 ⟨trivial, a1582, trivial⟩

theorem a1584 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0039.g1584 ⟨trivial, trivial, trivial, trivial⟩

theorem a1585 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0039.g1585 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a1584, trivial⟩

theorem a1586 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0039.g1586 ⟨a1585, a1583, trivial, trivial, trivial⟩

theorem a1587 : GoodAt (mkPar 11 4) tab11 [2, 3, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0039.g1587 ⟨trivial, trivial, trivial, trivial⟩

theorem a1588 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0039.g1588 ⟨a1587, trivial, a1586, trivial⟩

theorem a1589 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0039.g1589 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1590 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 29 Block0039.g1590 ⟨trivial, trivial, trivial, a1589, trivial, trivial⟩

theorem a1591 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0039.g1591 ⟨trivial, trivial, trivial, trivial⟩

theorem a1592 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0039.g1592 ⟨trivial, trivial, trivial, trivial⟩

theorem a1593 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0039.g1593 ⟨trivial, a1592, trivial⟩

theorem a1594 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0039.g1594 ⟨trivial, a1593, trivial, a1591, trivial⟩

theorem a1595 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0039.g1595 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1596 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0039.g1596 ⟨trivial, trivial, trivial, a1595, trivial⟩

theorem a1597 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0039.g1597 ⟨trivial, trivial, trivial, trivial⟩

theorem a1598 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0039.g1598 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1599 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0039.g1599 ⟨trivial, trivial, trivial, trivial, trivial, a1598, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
