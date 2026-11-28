module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

/-! # Gram checks for row 12112 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_30_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram383_right.bind (run row12112Orientation.signs 3 0x865265326130))).map Grid.toRows)
private def box12112_30_gram409_run0 : Option (Grid 12) := box12112_30_gram409_run0Rows.map Grid.ofRows
private theorem box12112_30_gram409_run0_eq : (box12112_30_gram383_right.bind (run row12112Orientation.signs 3 0x865265326130)) = box12112_30_gram409_run0 := by decide +kernel

private theorem box12112_30_gram409_run : box12112_30_gram383_right.bind (run row12112Orientation.signs 3 0x865265326130) = box12112_30_gram409_run0 :=
  box12112_30_gram409_run0_eq

private def box12112_30_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram409_run0 0 0 2 8 (-97240534856991) false).map Grid.toRows)
private def box12112_30_gram409_left : Option (Grid 12) := box12112_30_gram409_leftRows.map Grid.ofRows
private theorem box12112_30_gram409_left_eq : splitChild? row12112Orientation.signs box12112_30_gram409_run0 0 0 2 8 (-97240534856991) false = box12112_30_gram409_left := by decide +kernel

private def box12112_30_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram409_run0 0 0 2 8 (-97240534856991) true).map Grid.toRows)
private def box12112_30_gram409_right : Option (Grid 12) := box12112_30_gram409_rightRows.map Grid.ofRows
private theorem box12112_30_gram409_right_eq : splitChild? row12112Orientation.signs box12112_30_gram409_run0 0 0 2 8 (-97240534856991) true = box12112_30_gram409_right := by decide +kernel

private theorem box12112_30_gram410_run : box12112_30_gram409_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram409_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram409_left

private def box12112_30_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram409_left 0 0 2 3 (45618446920480) false).map Grid.toRows)
private def box12112_30_gram410_left : Option (Grid 12) := box12112_30_gram410_leftRows.map Grid.ofRows
private theorem box12112_30_gram410_left_eq : splitChild? row12112Orientation.signs box12112_30_gram409_left 0 0 2 3 (45618446920480) false = box12112_30_gram410_left := by decide +kernel

private def box12112_30_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram409_left 0 0 2 3 (45618446920480) true).map Grid.toRows)
private def box12112_30_gram410_right : Option (Grid 12) := box12112_30_gram410_rightRows.map Grid.ofRows
private theorem box12112_30_gram410_right_eq : splitChild? row12112Orientation.signs box12112_30_gram409_left 0 0 2 3 (45618446920480) true = box12112_30_gram410_right := by decide +kernel

private def box12112_30_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram410_left.bind (run row12112Orientation.signs 32 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372b263b37243819283b263b372936281329286b276b16576837283816351635162863261322130))).map Grid.toRows)
private def box12112_30_gram411_run0 : Option (Grid 12) := box12112_30_gram411_run0Rows.map Grid.ofRows
private theorem box12112_30_gram411_run0_eq : (box12112_30_gram410_left.bind (run row12112Orientation.signs 32 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372b263b37243819283b263b372936281329286b276b16576837283816351635162863261322130)) = box12112_30_gram411_run0 := by decide +kernel

private def box12112_30_gram411_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram411_run0.bind (run row12112Orientation.signs 12 0xb387b873b263b832b387b873b263b832b387b873b263b832))).map Grid.toRows)
private def box12112_30_gram411_run32 : Option (Grid 12) := box12112_30_gram411_run32Rows.map Grid.ofRows
private theorem box12112_30_gram411_run32_eq : (box12112_30_gram411_run0.bind (run row12112Orientation.signs 12 0xb387b873b263b832b387b873b263b832b387b873b263b832)) = box12112_30_gram411_run32 := by decide +kernel

private theorem box12112_30_gram411_run : box12112_30_gram410_left.bind (run row12112Orientation.signs 44 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372b263b37243819283b263b372936281329286b276b16576837283816351635162863261322130) = box12112_30_gram411_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372b263b37243819283b263b372936281329286b276b16576837283816351635162863261322130 box12112_30_gram411_run0_eq (box12112_30_gram411_run32_eq)

private def box12112_30_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram411_run32 0 0 3 6 (-36849439290305) false).map Grid.toRows)
private def box12112_30_gram411_left : Option (Grid 12) := box12112_30_gram411_leftRows.map Grid.ofRows
private theorem box12112_30_gram411_left_eq : splitChild? row12112Orientation.signs box12112_30_gram411_run32 0 0 3 6 (-36849439290305) false = box12112_30_gram411_left := by decide +kernel

private def box12112_30_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram411_run32 0 0 3 6 (-36849439290305) true).map Grid.toRows)
private def box12112_30_gram411_right : Option (Grid 12) := box12112_30_gram411_rightRows.map Grid.ofRows
private theorem box12112_30_gram411_right_eq : splitChild? row12112Orientation.signs box12112_30_gram411_run32 0 0 3 6 (-36849439290305) true = box12112_30_gram411_right := by decide +kernel

private def box12112_30_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram411_left.bind (run row12112Orientation.signs 32 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b8324310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b832b387b873b263b83240314310b387b873b263b832613260324031))).map Grid.toRows)
private def box12112_30_gram412_run0 : Option (Grid 12) := box12112_30_gram412_run0Rows.map Grid.ofRows
private theorem box12112_30_gram412_run0_eq : (box12112_30_gram411_left.bind (run row12112Orientation.signs 32 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b8324310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b832b387b873b263b83240314310b387b873b263b832613260324031)) = box12112_30_gram412_run0 := by decide +kernel

private def box12112_30_gram412_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram412_run0.bind (run row12112Orientation.signs 28 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b8324310b387b873b263))).map Grid.toRows)
private def box12112_30_gram412_run32 : Option (Grid 12) := box12112_30_gram412_run32Rows.map Grid.ofRows
private theorem box12112_30_gram412_run32_eq : (box12112_30_gram412_run0.bind (run row12112Orientation.signs 28 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b8324310b387b873b263)) = box12112_30_gram412_run32 := by decide +kernel

private theorem box12112_30_gram412_run : box12112_30_gram411_left.bind (run row12112Orientation.signs 60 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b8324310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b832b387b873b263b83240314310b387b873b263b832613260324031) = box12112_30_gram412_run32 :=
  run_from_eq row12112Orientation.signs 32 28 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b8324310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b832b387b873b263b83240314310b387b873b263b832613260324031 box12112_30_gram412_run0_eq (box12112_30_gram412_run32_eq)

private def box12112_30_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram412_run32 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram412_left : Option (Grid 12) := box12112_30_gram412_leftRows.map Grid.ofRows
private theorem box12112_30_gram412_left_eq : splitChild? row12112Orientation.signs box12112_30_gram412_run32 0 0 2 8 (-108467895340889) false = box12112_30_gram412_left := by decide +kernel

private def box12112_30_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram412_run32 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram412_right : Option (Grid 12) := box12112_30_gram412_rightRows.map Grid.ofRows
private theorem box12112_30_gram412_right_eq : splitChild? row12112Orientation.signs box12112_30_gram412_run32 0 0 2 8 (-108467895340889) true = box12112_30_gram412_right := by decide +kernel

private def box12112_30_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram412_left.bind (run row12112Orientation.signs 32 0x304143b2b43242314263645343b24231431054bab387429643b5b873b263b453645343b2b5324251403154bab387b263b453b832b532431054bab387b873b263b832b532b43242514031431054bab387b873b263b832b532b43242514031431054bab387b873b263b832b532b43240314310b387b873b263b83240314298b387b873b26351638453b832653251324381b3879283b873b2635382b8328132))).map Grid.toRows)
private def box12112_30_gram413_run0 : Option (Grid 12) := box12112_30_gram413_run0Rows.map Grid.ofRows
private theorem box12112_30_gram413_run0_eq : (box12112_30_gram412_left.bind (run row12112Orientation.signs 32 0x304143b2b43242314263645343b24231431054bab387429643b5b873b263b453645343b2b5324251403154bab387b263b453b832b532431054bab387b873b263b832b532b43242514031431054bab387b873b263b832b532b43242514031431054bab387b873b263b832b532b43240314310b387b873b263b83240314298b387b873b26351638453b832653251324381b3879283b873b2635382b8328132)) = box12112_30_gram413_run0 := by decide +kernel

private def box12112_30_gram413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram413_run0.bind (run row12112Orientation.signs 32 0x304143b2b43242314263645343b24231431054bab387429643b5b873b263b453645343b2b5324251403154bab387b263b453b832b532431054bab387b873b263b832b532b43242514031431054bab387b873b263b832b532b43242514031))).map Grid.toRows)
private def box12112_30_gram413_run32 : Option (Grid 12) := box12112_30_gram413_run32Rows.map Grid.ofRows
private theorem box12112_30_gram413_run32_eq : (box12112_30_gram413_run0.bind (run row12112Orientation.signs 32 0x304143b2b43242314263645343b24231431054bab387429643b5b873b263b453645343b2b5324251403154bab387b263b453b832b532431054bab387b873b263b832b532b43242514031431054bab387b873b263b832b532b43242514031)) = box12112_30_gram413_run32 := by decide +kernel

private def box12112_30_gram413_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram413_run32.bind (run row12112Orientation.signs 15 0x304143b2b43242314263645343b24231431054bab387429643b5b873b263))).map Grid.toRows)
private def box12112_30_gram413_run64 : Option (Grid 12) := box12112_30_gram413_run64Rows.map Grid.ofRows
private theorem box12112_30_gram413_run64_eq : (box12112_30_gram413_run32.bind (run row12112Orientation.signs 15 0x304143b2b43242314263645343b24231431054bab387429643b5b873b263)) = box12112_30_gram413_run64 := by decide +kernel

private theorem box12112_30_gram413_run : box12112_30_gram412_left.bind (run row12112Orientation.signs 79 0x304143b2b43242314263645343b24231431054bab387429643b5b873b263b453645343b2b5324251403154bab387b263b453b832b532431054bab387b873b263b832b532b43242514031431054bab387b873b263b832b532b43242514031431054bab387b873b263b832b532b43240314310b387b873b263b83240314298b387b873b26351638453b832653251324381b3879283b873b2635382b8328132) = box12112_30_gram413_run64 :=
  run_from_eq row12112Orientation.signs 32 47 0x304143b2b43242314263645343b24231431054bab387429643b5b873b263b453645343b2b5324251403154bab387b263b453b832b532431054bab387b873b263b832b532b43242514031431054bab387b873b263b832b532b43242514031431054bab387b873b263b832b532b43240314310b387b873b263b83240314298b387b873b26351638453b832653251324381b3879283b873b2635382b8328132 box12112_30_gram413_run0_eq (run_from_eq row12112Orientation.signs 32 15 0x304143b2b43242314263645343b24231431054bab387429643b5b873b263b453645343b2b5324251403154bab387b263b453b832b532431054bab387b873b263b832b532b43242514031431054bab387b873b263b832b532b43242514031 box12112_30_gram413_run32_eq (box12112_30_gram413_run64_eq))

def box12112_30_gram413 : Tree 12 := .close 79 0x304143b2b43242314263645343b24231431054bab387429643b5b873b263b453645343b2b5324251403154bab387b263b453b832b532431054bab387b873b263b832b532b43242514031431054bab387b873b263b832b532b43242514031431054bab387b873b263b832b532b43240314310b387b873b263b83240314298b387b873b26351638453b832653251324381b3879283b873b2635382b8328132
private theorem box12112_30_gram413_checked : box12112_30_gram413.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram412_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram413_run (by decide +kernel)

private def box12112_30_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram412_right.bind (run row12112Orientation.signs 32 0xb53151baa1b8b3875386b1a4b873a182b5326532b432b132425154baa2b8b387429653869286a8b586b3b873b863b563b2635163b5326532b432513264804298b38742859283b87384535382b83286328132))).map Grid.toRows)
private def box12112_30_gram414_run0 : Option (Grid 12) := box12112_30_gram414_run0Rows.map Grid.ofRows
private theorem box12112_30_gram414_run0_eq : (box12112_30_gram412_right.bind (run row12112Orientation.signs 32 0xb53151baa1b8b3875386b1a4b873a182b5326532b432b132425154baa2b8b387429653869286a8b586b3b873b863b563b2635163b5326532b432513264804298b38742859283b87384535382b83286328132)) = box12112_30_gram414_run0 := by decide +kernel

private def box12112_30_gram414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram414_run0.bind (run row12112Orientation.signs 9 0xb53151baa1b8b3875386b1a4b873a182b532))).map Grid.toRows)
private def box12112_30_gram414_run32 : Option (Grid 12) := box12112_30_gram414_run32Rows.map Grid.ofRows
private theorem box12112_30_gram414_run32_eq : (box12112_30_gram414_run0.bind (run row12112Orientation.signs 9 0xb53151baa1b8b3875386b1a4b873a182b532)) = box12112_30_gram414_run32 := by decide +kernel

private theorem box12112_30_gram414_run : box12112_30_gram412_right.bind (run row12112Orientation.signs 41 0xb53151baa1b8b3875386b1a4b873a182b5326532b432b132425154baa2b8b387429653869286a8b586b3b873b863b563b2635163b5326532b432513264804298b38742859283b87384535382b83286328132) = box12112_30_gram414_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb53151baa1b8b3875386b1a4b873a182b5326532b432b132425154baa2b8b387429653869286a8b586b3b873b863b563b2635163b5326532b432513264804298b38742859283b87384535382b83286328132 box12112_30_gram414_run0_eq (box12112_30_gram414_run32_eq)

def box12112_30_gram414 : Tree 12 := .close 41 0xb53151baa1b8b3875386b1a4b873a182b5326532b432b132425154baa2b8b387429653869286a8b586b3b873b863b563b2635163b5326532b432513264804298b38742859283b87384535382b83286328132
private theorem box12112_30_gram414_checked : box12112_30_gram414.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram412_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram414_run (by decide +kernel)

def box12112_30_gram412 : Tree 12 := .split 60 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b8324310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b832b387b873b263b83240314310b387b873b263b832613260324031 2 8 (-108467895340889) box12112_30_gram413 box12112_30_gram414
private theorem box12112_30_gram412_checked : box12112_30_gram412.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram411_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram412_run box12112_30_gram412_left_eq box12112_30_gram412_right_eq box12112_30_gram413_checked box12112_30_gram414_checked

private def box12112_30_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram411_right.bind (run row12112Orientation.signs 32 0x543151baa1b8a8b5b1a4a154b87343b2b832b532b432b1325132423154bab38742965386928686b3b873b563b263b453645343b2425154bab387538686b3b873b563b263b8326532b4324251431054bab3875386b8738673b563b2635163b8326532b4325132403143104298b387538676b3b8738673b263b832653240314310b387538676b3b873b863b263653240314310b387b873b86386324031))).map Grid.toRows)
private def box12112_30_gram415_run0 : Option (Grid 12) := box12112_30_gram415_run0Rows.map Grid.ofRows
private theorem box12112_30_gram415_run0_eq : (box12112_30_gram411_right.bind (run row12112Orientation.signs 32 0x543151baa1b8a8b5b1a4a154b87343b2b832b532b432b1325132423154bab38742965386928686b3b873b563b263b453645343b2425154bab387538686b3b873b563b263b8326532b4324251431054bab3875386b8738673b563b2635163b8326532b4325132403143104298b387538676b3b8738673b263b832653240314310b387538676b3b873b863b263653240314310b387b873b86386324031)) = box12112_30_gram415_run0 := by decide +kernel

private def box12112_30_gram415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram415_run0.bind (run row12112Orientation.signs 32 0x543151baa1b8a8b5b1a4a154b87343b2b832b532b432b1325132423154bab38742965386928686b3b873b563b263b453645343b2425154bab387538686b3b873b563b263b8326532b4324251431054bab3875386b8738673b563b263))).map Grid.toRows)
private def box12112_30_gram415_run32 : Option (Grid 12) := box12112_30_gram415_run32Rows.map Grid.ofRows
private theorem box12112_30_gram415_run32_eq : (box12112_30_gram415_run0.bind (run row12112Orientation.signs 32 0x543151baa1b8a8b5b1a4a154b87343b2b832b532b432b1325132423154bab38742965386928686b3b873b563b263b453645343b2425154bab387538686b3b873b563b263b8326532b4324251431054bab3875386b8738673b563b263)) = box12112_30_gram415_run32 := by decide +kernel

private def box12112_30_gram415_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram415_run32.bind (run row12112Orientation.signs 14 0x543151baa1b8a8b5b1a4a154b87343b2b832b532b432b13251324231))).map Grid.toRows)
private def box12112_30_gram415_run64 : Option (Grid 12) := box12112_30_gram415_run64Rows.map Grid.ofRows
private theorem box12112_30_gram415_run64_eq : (box12112_30_gram415_run32.bind (run row12112Orientation.signs 14 0x543151baa1b8a8b5b1a4a154b87343b2b832b532b432b13251324231)) = box12112_30_gram415_run64 := by decide +kernel

private theorem box12112_30_gram415_run : box12112_30_gram411_right.bind (run row12112Orientation.signs 78 0x543151baa1b8a8b5b1a4a154b87343b2b832b532b432b1325132423154bab38742965386928686b3b873b563b263b453645343b2425154bab387538686b3b873b563b263b8326532b4324251431054bab3875386b8738673b563b2635163b8326532b4325132403143104298b387538676b3b8738673b263b832653240314310b387538676b3b873b863b263653240314310b387b873b86386324031) = box12112_30_gram415_run64 :=
  run_from_eq row12112Orientation.signs 32 46 0x543151baa1b8a8b5b1a4a154b87343b2b832b532b432b1325132423154bab38742965386928686b3b873b563b263b453645343b2425154bab387538686b3b873b563b263b8326532b4324251431054bab3875386b8738673b563b2635163b8326532b4325132403143104298b387538676b3b8738673b263b832653240314310b387538676b3b873b863b263653240314310b387b873b86386324031 box12112_30_gram415_run0_eq (run_from_eq row12112Orientation.signs 32 14 0x543151baa1b8a8b5b1a4a154b87343b2b832b532b432b1325132423154bab38742965386928686b3b873b563b263b453645343b2425154bab387538686b3b873b563b263b8326532b4324251431054bab3875386b8738673b563b263 box12112_30_gram415_run32_eq (box12112_30_gram415_run64_eq))

def box12112_30_gram415 : Tree 12 := .close 78 0x543151baa1b8a8b5b1a4a154b87343b2b832b532b432b1325132423154bab38742965386928686b3b873b563b263b453645343b2425154bab387538686b3b873b563b263b8326532b4324251431054bab3875386b8738673b563b2635163b8326532b4325132403143104298b387538676b3b8738673b263b832653240314310b387538676b3b873b863b263653240314310b387b873b86386324031
private theorem box12112_30_gram415_checked : box12112_30_gram415.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram411_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram415_run (by decide +kernel)

def box12112_30_gram411 : Tree 12 := .split 44 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372b263b37243819283b263b372936281329286b276b16576837283816351635162863261322130 3 6 (-36849439290305) box12112_30_gram412 box12112_30_gram415
private theorem box12112_30_gram411_checked : box12112_30_gram411.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram410_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram411_run box12112_30_gram411_left_eq box12112_30_gram411_right_eq box12112_30_gram412_checked box12112_30_gram415_checked

private def box12112_30_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram410_right.bind (run row12112Orientation.signs 8 0x86528152653251325382516261322130))).map Grid.toRows)
private def box12112_30_gram416_run0 : Option (Grid 12) := box12112_30_gram416_run0Rows.map Grid.ofRows
private theorem box12112_30_gram416_run0_eq : (box12112_30_gram410_right.bind (run row12112Orientation.signs 8 0x86528152653251325382516261322130)) = box12112_30_gram416_run0 := by decide +kernel

private theorem box12112_30_gram416_run : box12112_30_gram410_right.bind (run row12112Orientation.signs 8 0x86528152653251325382516261322130) = box12112_30_gram416_run0 :=
  box12112_30_gram416_run0_eq

private def box12112_30_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram416_run0 0 0 3 6 (-36849439290305) false).map Grid.toRows)
private def box12112_30_gram416_left : Option (Grid 12) := box12112_30_gram416_leftRows.map Grid.ofRows
private theorem box12112_30_gram416_left_eq : splitChild? row12112Orientation.signs box12112_30_gram416_run0 0 0 3 6 (-36849439290305) false = box12112_30_gram416_left := by decide +kernel

private def box12112_30_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram416_run0 0 0 3 6 (-36849439290305) true).map Grid.toRows)
private def box12112_30_gram416_right : Option (Grid 12) := box12112_30_gram416_rightRows.map Grid.ofRows
private theorem box12112_30_gram416_right_eq : splitChild? row12112Orientation.signs box12112_30_gram416_run0 0 0 3 6 (-36849439290305) true = box12112_30_gram416_right := by decide +kernel

private def box12112_30_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram416_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_30_gram417_run0 : Option (Grid 12) := box12112_30_gram417_run0Rows.map Grid.ofRows
private theorem box12112_30_gram417_run0_eq : (box12112_30_gram416_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_30_gram417_run0 := by decide +kernel

private theorem box12112_30_gram417_run : box12112_30_gram416_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_30_gram417_run0 :=
  box12112_30_gram417_run0_eq

private def box12112_30_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram417_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram417_left : Option (Grid 12) := box12112_30_gram417_leftRows.map Grid.ofRows
private theorem box12112_30_gram417_left_eq : splitChild? row12112Orientation.signs box12112_30_gram417_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram417_left := by decide +kernel

private def box12112_30_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram417_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram417_right : Option (Grid 12) := box12112_30_gram417_rightRows.map Grid.ofRows
private theorem box12112_30_gram417_right_eq : splitChild? row12112Orientation.signs box12112_30_gram417_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram417_right := by decide +kernel

private def box12112_30_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram417_left.bind (run row12112Orientation.signs 3 0x928680638632))).map Grid.toRows)
private def box12112_30_gram418_run0 : Option (Grid 12) := box12112_30_gram418_run0Rows.map Grid.ofRows
private theorem box12112_30_gram418_run0_eq : (box12112_30_gram417_left.bind (run row12112Orientation.signs 3 0x928680638632)) = box12112_30_gram418_run0 := by decide +kernel

private theorem box12112_30_gram418_run : box12112_30_gram417_left.bind (run row12112Orientation.signs 3 0x928680638632) = box12112_30_gram418_run0 :=
  box12112_30_gram418_run0_eq

private def box12112_30_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram418_run0 0 0 2 3 (53489484403919) false).map Grid.toRows)
private def box12112_30_gram418_left : Option (Grid 12) := box12112_30_gram418_leftRows.map Grid.ofRows
private theorem box12112_30_gram418_left_eq : splitChild? row12112Orientation.signs box12112_30_gram418_run0 0 0 2 3 (53489484403919) false = box12112_30_gram418_left := by decide +kernel

private def box12112_30_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram418_run0 0 0 2 3 (53489484403919) true).map Grid.toRows)
private def box12112_30_gram418_right : Option (Grid 12) := box12112_30_gram418_rightRows.map Grid.ofRows
private theorem box12112_30_gram418_right_eq : splitChild? row12112Orientation.signs box12112_30_gram418_run0 0 0 2 3 (53489484403919) true = box12112_30_gram418_right := by decide +kernel

private def box12112_30_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram418_left.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130))).map Grid.toRows)
private def box12112_30_gram419_run0 : Option (Grid 12) := box12112_30_gram419_run0Rows.map Grid.ofRows
private theorem box12112_30_gram419_run0_eq : (box12112_30_gram418_left.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130)) = box12112_30_gram419_run0 := by decide +kernel

private theorem box12112_30_gram419_run : box12112_30_gram418_left.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130) = box12112_30_gram419_run0 :=
  box12112_30_gram419_run0_eq

def box12112_30_gram419 : Tree 12 := .close 7 0x8194918284618632813261322130
private theorem box12112_30_gram419_checked : box12112_30_gram419.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram418_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram419_run (by decide +kernel)

private def box12112_30_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram418_right.bind (run row12112Orientation.signs 21 0x816486928491649164819271864164809182713284919286918672839182863281326132803260322130))).map Grid.toRows)
private def box12112_30_gram420_run0 : Option (Grid 12) := box12112_30_gram420_run0Rows.map Grid.ofRows
private theorem box12112_30_gram420_run0_eq : (box12112_30_gram418_right.bind (run row12112Orientation.signs 21 0x816486928491649164819271864164809182713284919286918672839182863281326132803260322130)) = box12112_30_gram420_run0 := by decide +kernel

private theorem box12112_30_gram420_run : box12112_30_gram418_right.bind (run row12112Orientation.signs 21 0x816486928491649164819271864164809182713284919286918672839182863281326132803260322130) = box12112_30_gram420_run0 :=
  box12112_30_gram420_run0_eq

def box12112_30_gram420 : Tree 12 := .close 21 0x816486928491649164819271864164809182713284919286918672839182863281326132803260322130
private theorem box12112_30_gram420_checked : box12112_30_gram420.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram418_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram420_run (by decide +kernel)

def box12112_30_gram418 : Tree 12 := .split 3 0x928680638632 2 3 (53489484403919) box12112_30_gram419 box12112_30_gram420
private theorem box12112_30_gram418_checked : box12112_30_gram418.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram417_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram418_run box12112_30_gram418_left_eq box12112_30_gram418_right_eq box12112_30_gram419_checked box12112_30_gram420_checked

private theorem box12112_30_gram421_run : box12112_30_gram417_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram417_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram417_right

private def box12112_30_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram417_right 0 0 2 3 (53489484403919) false).map Grid.toRows)
private def box12112_30_gram421_left : Option (Grid 12) := box12112_30_gram421_leftRows.map Grid.ofRows
private theorem box12112_30_gram421_left_eq : splitChild? row12112Orientation.signs box12112_30_gram417_right 0 0 2 3 (53489484403919) false = box12112_30_gram421_left := by decide +kernel

private def box12112_30_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram417_right 0 0 2 3 (53489484403919) true).map Grid.toRows)
private def box12112_30_gram421_right : Option (Grid 12) := box12112_30_gram421_rightRows.map Grid.ofRows
private theorem box12112_30_gram421_right_eq : splitChild? row12112Orientation.signs box12112_30_gram417_right 0 0 2 3 (53489484403919) true = box12112_30_gram421_right := by decide +kernel

private def box12112_30_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram421_left.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130))).map Grid.toRows)
private def box12112_30_gram422_run0 : Option (Grid 12) := box12112_30_gram422_run0Rows.map Grid.ofRows
private theorem box12112_30_gram422_run0_eq : (box12112_30_gram421_left.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130)) = box12112_30_gram422_run0 := by decide +kernel

private theorem box12112_30_gram422_run : box12112_30_gram421_left.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130) = box12112_30_gram422_run0 :=
  box12112_30_gram422_run0_eq

def box12112_30_gram422 : Tree 12 := .close 7 0x8194918284618632813261322130
private theorem box12112_30_gram422_checked : box12112_30_gram422.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram421_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram422_run (by decide +kernel)

private def box12112_30_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram421_right.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130))).map Grid.toRows)
private def box12112_30_gram423_run0 : Option (Grid 12) := box12112_30_gram423_run0Rows.map Grid.ofRows
private theorem box12112_30_gram423_run0_eq : (box12112_30_gram421_right.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130)) = box12112_30_gram423_run0 := by decide +kernel

private theorem box12112_30_gram423_run : box12112_30_gram421_right.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130) = box12112_30_gram423_run0 :=
  box12112_30_gram423_run0_eq

def box12112_30_gram423 : Tree 12 := .close 7 0x8194918284618632813261322130
private theorem box12112_30_gram423_checked : box12112_30_gram423.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram421_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram423_run (by decide +kernel)

def box12112_30_gram421 : Tree 12 := .split 0 0x0 2 3 (53489484403919) box12112_30_gram422 box12112_30_gram423
private theorem box12112_30_gram421_checked : box12112_30_gram421.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram417_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram421_run box12112_30_gram421_left_eq box12112_30_gram421_right_eq box12112_30_gram422_checked box12112_30_gram423_checked

def box12112_30_gram417 : Tree 12 := .split 1 0x6032 2 8 (-108467895340889) box12112_30_gram418 box12112_30_gram421
private theorem box12112_30_gram417_checked : box12112_30_gram417.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram416_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram417_run box12112_30_gram417_left_eq box12112_30_gram417_right_eq box12112_30_gram418_checked box12112_30_gram421_checked

private def box12112_30_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram416_right.bind (run row12112Orientation.signs 4 0xb376b16576838632))).map Grid.toRows)
private def box12112_30_gram424_run0 : Option (Grid 12) := box12112_30_gram424_run0Rows.map Grid.ofRows
private theorem box12112_30_gram424_run0_eq : (box12112_30_gram416_right.bind (run row12112Orientation.signs 4 0xb376b16576838632)) = box12112_30_gram424_run0 := by decide +kernel

private theorem box12112_30_gram424_run : box12112_30_gram416_right.bind (run row12112Orientation.signs 4 0xb376b16576838632) = box12112_30_gram424_run0 :=
  box12112_30_gram424_run0_eq

private def box12112_30_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram424_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram424_left : Option (Grid 12) := box12112_30_gram424_leftRows.map Grid.ofRows
private theorem box12112_30_gram424_left_eq : splitChild? row12112Orientation.signs box12112_30_gram424_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram424_left := by decide +kernel

private def box12112_30_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram424_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram424_right : Option (Grid 12) := box12112_30_gram424_rightRows.map Grid.ofRows
private theorem box12112_30_gram424_right_eq : splitChild? row12112Orientation.signs box12112_30_gram424_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram424_right := by decide +kernel

private def box12112_30_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram424_left.bind (run row12112Orientation.signs 4 0xb263b3727283b263))).map Grid.toRows)
private def box12112_30_gram425_run0 : Option (Grid 12) := box12112_30_gram425_run0Rows.map Grid.ofRows
private theorem box12112_30_gram425_run0_eq : (box12112_30_gram424_left.bind (run row12112Orientation.signs 4 0xb263b3727283b263)) = box12112_30_gram425_run0 := by decide +kernel

private theorem box12112_30_gram425_run : box12112_30_gram424_left.bind (run row12112Orientation.signs 4 0xb263b3727283b263) = box12112_30_gram425_run0 :=
  box12112_30_gram425_run0_eq

private def box12112_30_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram425_run0 0 0 2 3 (53489484403919) false).map Grid.toRows)
private def box12112_30_gram425_left : Option (Grid 12) := box12112_30_gram425_leftRows.map Grid.ofRows
private theorem box12112_30_gram425_left_eq : splitChild? row12112Orientation.signs box12112_30_gram425_run0 0 0 2 3 (53489484403919) false = box12112_30_gram425_left := by decide +kernel

private def box12112_30_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram425_run0 0 0 2 3 (53489484403919) true).map Grid.toRows)
private def box12112_30_gram425_right : Option (Grid 12) := box12112_30_gram425_rightRows.map Grid.ofRows
private theorem box12112_30_gram425_right_eq : splitChild? row12112Orientation.signs box12112_30_gram425_run0 0 0 2 3 (53489484403919) true = box12112_30_gram425_right := by decide +kernel

private def box12112_30_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram425_left.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130))).map Grid.toRows)
private def box12112_30_gram426_run0 : Option (Grid 12) := box12112_30_gram426_run0Rows.map Grid.ofRows
private theorem box12112_30_gram426_run0_eq : (box12112_30_gram425_left.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130)) = box12112_30_gram426_run0 := by decide +kernel

private theorem box12112_30_gram426_run : box12112_30_gram425_left.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130) = box12112_30_gram426_run0 :=
  box12112_30_gram426_run0_eq

def box12112_30_gram426 : Tree 12 := .close 7 0x8194918284618632813261322130
private theorem box12112_30_gram426_checked : box12112_30_gram426.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram425_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram426_run (by decide +kernel)

private def box12112_30_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram425_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b263b372917265327132513292867283b2635382b37286322130))).map Grid.toRows)
private def box12112_30_gram427_run0 : Option (Grid 12) := box12112_30_gram427_run0Rows.map Grid.ofRows
private theorem box12112_30_gram427_run0_eq : (box12112_30_gram425_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b263b372917265327132513292867283b2635382b37286322130)) = box12112_30_gram427_run0 := by decide +kernel

private theorem box12112_30_gram427_run : box12112_30_gram425_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b263b372917265327132513292867283b2635382b37286322130) = box12112_30_gram427_run0 :=
  box12112_30_gram427_run0_eq

def box12112_30_gram427 : Tree 12 := .close 17 0x21b7b1a5a194b563b263b372917265327132513292867283b2635382b37286322130
private theorem box12112_30_gram427_checked : box12112_30_gram427.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram425_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram427_run (by decide +kernel)

def box12112_30_gram425 : Tree 12 := .split 4 0xb263b3727283b263 2 3 (53489484403919) box12112_30_gram426 box12112_30_gram427
private theorem box12112_30_gram425_checked : box12112_30_gram425.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram424_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram425_run box12112_30_gram425_left_eq box12112_30_gram425_right_eq box12112_30_gram426_checked box12112_30_gram427_checked

private theorem box12112_30_gram428_run : box12112_30_gram424_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram424_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram424_right

private def box12112_30_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram424_right 0 0 2 3 (53489484403919) false).map Grid.toRows)
private def box12112_30_gram428_left : Option (Grid 12) := box12112_30_gram428_leftRows.map Grid.ofRows
private theorem box12112_30_gram428_left_eq : splitChild? row12112Orientation.signs box12112_30_gram424_right 0 0 2 3 (53489484403919) false = box12112_30_gram428_left := by decide +kernel

private def box12112_30_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram424_right 0 0 2 3 (53489484403919) true).map Grid.toRows)
private def box12112_30_gram428_right : Option (Grid 12) := box12112_30_gram428_rightRows.map Grid.ofRows
private theorem box12112_30_gram428_right_eq : splitChild? row12112Orientation.signs box12112_30_gram424_right 0 0 2 3 (53489484403919) true = box12112_30_gram428_right := by decide +kernel

private def box12112_30_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram428_left.bind (run row12112Orientation.signs 12 0x619491846483845343818461538291828632813261322130))).map Grid.toRows)
private def box12112_30_gram429_run0 : Option (Grid 12) := box12112_30_gram429_run0Rows.map Grid.ofRows
private theorem box12112_30_gram429_run0_eq : (box12112_30_gram428_left.bind (run row12112Orientation.signs 12 0x619491846483845343818461538291828632813261322130)) = box12112_30_gram429_run0 := by decide +kernel

private theorem box12112_30_gram429_run : box12112_30_gram428_left.bind (run row12112Orientation.signs 12 0x619491846483845343818461538291828632813261322130) = box12112_30_gram429_run0 :=
  box12112_30_gram429_run0_eq

def box12112_30_gram429 : Tree 12 := .close 12 0x619491846483845343818461538291828632813261322130
private theorem box12112_30_gram429_checked : box12112_30_gram429.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram428_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram429_run (by decide +kernel)

private def box12112_30_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram428_right.bind (run row12112Orientation.signs 6 0x819491828461813261322130))).map Grid.toRows)
private def box12112_30_gram430_run0 : Option (Grid 12) := box12112_30_gram430_run0Rows.map Grid.ofRows
private theorem box12112_30_gram430_run0_eq : (box12112_30_gram428_right.bind (run row12112Orientation.signs 6 0x819491828461813261322130)) = box12112_30_gram430_run0 := by decide +kernel

private theorem box12112_30_gram430_run : box12112_30_gram428_right.bind (run row12112Orientation.signs 6 0x819491828461813261322130) = box12112_30_gram430_run0 :=
  box12112_30_gram430_run0_eq

def box12112_30_gram430 : Tree 12 := .close 6 0x819491828461813261322130
private theorem box12112_30_gram430_checked : box12112_30_gram430.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram428_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram430_run (by decide +kernel)

def box12112_30_gram428 : Tree 12 := .split 0 0x0 2 3 (53489484403919) box12112_30_gram429 box12112_30_gram430
private theorem box12112_30_gram428_checked : box12112_30_gram428.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram424_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram428_run box12112_30_gram428_left_eq box12112_30_gram428_right_eq box12112_30_gram429_checked box12112_30_gram430_checked

def box12112_30_gram424 : Tree 12 := .split 4 0xb376b16576838632 2 8 (-108467895340889) box12112_30_gram425 box12112_30_gram428
private theorem box12112_30_gram424_checked : box12112_30_gram424.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram416_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram424_run box12112_30_gram424_left_eq box12112_30_gram424_right_eq box12112_30_gram425_checked box12112_30_gram428_checked

def box12112_30_gram416 : Tree 12 := .split 8 0x86528152653251325382516261322130 3 6 (-36849439290305) box12112_30_gram417 box12112_30_gram424
private theorem box12112_30_gram416_checked : box12112_30_gram416.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram410_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram416_run box12112_30_gram416_left_eq box12112_30_gram416_right_eq box12112_30_gram417_checked box12112_30_gram424_checked

def box12112_30_gram410 : Tree 12 := .split 0 0x0 2 3 (45618446920480) box12112_30_gram411 box12112_30_gram416
private theorem box12112_30_gram410_checked : box12112_30_gram410.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram409_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram410_run box12112_30_gram410_left_eq box12112_30_gram410_right_eq box12112_30_gram411_checked box12112_30_gram416_checked

private def box12112_30_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram409_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_30_gram431_run0 : Option (Grid 12) := box12112_30_gram431_run0Rows.map Grid.ofRows
private theorem box12112_30_gram431_run0_eq : (box12112_30_gram409_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_30_gram431_run0 := by decide +kernel

private theorem box12112_30_gram431_run : box12112_30_gram409_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_30_gram431_run0 :=
  box12112_30_gram431_run0_eq

private def box12112_30_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram431_run0 0 0 2 3 (45618446920480) false).map Grid.toRows)
private def box12112_30_gram431_left : Option (Grid 12) := box12112_30_gram431_leftRows.map Grid.ofRows
private theorem box12112_30_gram431_left_eq : splitChild? row12112Orientation.signs box12112_30_gram431_run0 0 0 2 3 (45618446920480) false = box12112_30_gram431_left := by decide +kernel

private def box12112_30_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram431_run0 0 0 2 3 (45618446920480) true).map Grid.toRows)
private def box12112_30_gram431_right : Option (Grid 12) := box12112_30_gram431_rightRows.map Grid.ofRows
private theorem box12112_30_gram431_right_eq : splitChild? row12112Orientation.signs box12112_30_gram431_run0 0 0 2 3 (45618446920480) true = box12112_30_gram431_right := by decide +kernel

private def box12112_30_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram431_left.bind (run row12112Orientation.signs 21 0xb273b263b36263b7b3877683b873b273863263b7b3877683b873b863b372863263b7b276768372838632))).map Grid.toRows)
private def box12112_30_gram432_run0 : Option (Grid 12) := box12112_30_gram432_run0Rows.map Grid.ofRows
private theorem box12112_30_gram432_run0_eq : (box12112_30_gram431_left.bind (run row12112Orientation.signs 21 0xb273b263b36263b7b3877683b873b273863263b7b3877683b873b863b372863263b7b276768372838632)) = box12112_30_gram432_run0 := by decide +kernel

private theorem box12112_30_gram432_run : box12112_30_gram431_left.bind (run row12112Orientation.signs 21 0xb273b263b36263b7b3877683b873b273863263b7b3877683b873b863b372863263b7b276768372838632) = box12112_30_gram432_run0 :=
  box12112_30_gram432_run0_eq

def box12112_30_gram432 : Tree 12 := .close 21 0xb273b263b36263b7b3877683b873b273863263b7b3877683b873b863b372863263b7b276768372838632
private theorem box12112_30_gram432_checked : box12112_30_gram432.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram431_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram432_run (by decide +kernel)

private def box12112_30_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram431_right.bind (run row12112Orientation.signs 11 0x43626432428184314321431042104031438181322130))).map Grid.toRows)
private def box12112_30_gram433_run0 : Option (Grid 12) := box12112_30_gram433_run0Rows.map Grid.ofRows
private theorem box12112_30_gram433_run0_eq : (box12112_30_gram431_right.bind (run row12112Orientation.signs 11 0x43626432428184314321431042104031438181322130)) = box12112_30_gram433_run0 := by decide +kernel

private theorem box12112_30_gram433_run : box12112_30_gram431_right.bind (run row12112Orientation.signs 11 0x43626432428184314321431042104031438181322130) = box12112_30_gram433_run0 :=
  box12112_30_gram433_run0_eq

def box12112_30_gram433 : Tree 12 := .close 11 0x43626432428184314321431042104031438181322130
private theorem box12112_30_gram433_checked : box12112_30_gram433.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram431_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram433_run (by decide +kernel)

def box12112_30_gram431 : Tree 12 := .split 1 0x4285 2 3 (45618446920480) box12112_30_gram432 box12112_30_gram433
private theorem box12112_30_gram431_checked : box12112_30_gram431.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram409_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram431_run box12112_30_gram431_left_eq box12112_30_gram431_right_eq box12112_30_gram432_checked box12112_30_gram433_checked

def box12112_30_gram409 : Tree 12 := .split 3 0x865265326130 2 8 (-97240534856991) box12112_30_gram410 box12112_30_gram431
theorem box12112_30_gram409_checked : box12112_30_gram409.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram383_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram409_run box12112_30_gram409_left_eq box12112_30_gram409_right_eq box12112_30_gram410_checked box12112_30_gram431_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
