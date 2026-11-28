module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_1_gram401_run : box27686_1_gram400_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram400_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram400_left

private def box27686_1_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram400_left 0 0 3 7 (82722108124927) false).map Grid.toRows)
private def box27686_1_gram401_left : Option (Grid 12) := box27686_1_gram401_leftRows.map Grid.ofRows
private theorem box27686_1_gram401_left_eq : splitChild? row27686Orientation.signs box27686_1_gram400_left 0 0 3 7 (82722108124927) false = box27686_1_gram401_left := by decide +kernel

private def box27686_1_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram400_left 0 0 3 7 (82722108124927) true).map Grid.toRows)
private def box27686_1_gram401_right : Option (Grid 12) := box27686_1_gram401_rightRows.map Grid.ofRows
private theorem box27686_1_gram401_right_eq : splitChild? row27686Orientation.signs box27686_1_gram400_left 0 0 3 7 (82722108124927) true = box27686_1_gram401_right := by decide +kernel

private def box27686_1_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram401_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_1_gram402_run0 : Option (Grid 12) := box27686_1_gram402_run0Rows.map Grid.ofRows
private theorem box27686_1_gram402_run0_eq : (box27686_1_gram401_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_1_gram402_run0 := by decide +kernel

private theorem box27686_1_gram402_run : box27686_1_gram401_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_1_gram402_run0 :=
  box27686_1_gram402_run0_eq

private def box27686_1_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram402_run0 0 0 1 7 (-37896595626460) false).map Grid.toRows)
private def box27686_1_gram402_left : Option (Grid 12) := box27686_1_gram402_leftRows.map Grid.ofRows
private theorem box27686_1_gram402_left_eq : splitChild? row27686Orientation.signs box27686_1_gram402_run0 0 0 1 7 (-37896595626460) false = box27686_1_gram402_left := by decide +kernel

private def box27686_1_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram402_run0 0 0 1 7 (-37896595626460) true).map Grid.toRows)
private def box27686_1_gram402_right : Option (Grid 12) := box27686_1_gram402_rightRows.map Grid.ofRows
private theorem box27686_1_gram402_right_eq : splitChild? row27686Orientation.signs box27686_1_gram402_run0 0 0 1 7 (-37896595626460) true = box27686_1_gram402_right := by decide +kernel

private def box27686_1_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram402_left.bind (run row27686Orientation.signs 13 0xa187a184817487418490984084a78493807387a1a47143717031))).map Grid.toRows)
private def box27686_1_gram403_run0 : Option (Grid 12) := box27686_1_gram403_run0Rows.map Grid.ofRows
private theorem box27686_1_gram403_run0_eq : (box27686_1_gram402_left.bind (run row27686Orientation.signs 13 0xa187a184817487418490984084a78493807387a1a47143717031)) = box27686_1_gram403_run0 := by decide +kernel

private theorem box27686_1_gram403_run : box27686_1_gram402_left.bind (run row27686Orientation.signs 13 0xa187a184817487418490984084a78493807387a1a47143717031) = box27686_1_gram403_run0 :=
  box27686_1_gram403_run0_eq

def box27686_1_gram403 : Tree 12 := .close 13 0xa187a184817487418490984084a78493807387a1a47143717031
private theorem box27686_1_gram403_checked : box27686_1_gram403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram402_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram403_run (by decide +kernel)

private def box27686_1_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram402_right.bind (run row27686Orientation.signs 9 0x213032102130321021732130321021738471))).map Grid.toRows)
private def box27686_1_gram404_run0 : Option (Grid 12) := box27686_1_gram404_run0Rows.map Grid.ofRows
private theorem box27686_1_gram404_run0_eq : (box27686_1_gram402_right.bind (run row27686Orientation.signs 9 0x213032102130321021732130321021738471)) = box27686_1_gram404_run0 := by decide +kernel

private theorem box27686_1_gram404_run : box27686_1_gram402_right.bind (run row27686Orientation.signs 9 0x213032102130321021732130321021738471) = box27686_1_gram404_run0 :=
  box27686_1_gram404_run0_eq

private def box27686_1_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram404_run0 0 0 1 10 (37896595626460) false).map Grid.toRows)
private def box27686_1_gram404_left : Option (Grid 12) := box27686_1_gram404_leftRows.map Grid.ofRows
private theorem box27686_1_gram404_left_eq : splitChild? row27686Orientation.signs box27686_1_gram404_run0 0 0 1 10 (37896595626460) false = box27686_1_gram404_left := by decide +kernel

private def box27686_1_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram404_run0 0 0 1 10 (37896595626460) true).map Grid.toRows)
private def box27686_1_gram404_right : Option (Grid 12) := box27686_1_gram404_rightRows.map Grid.ofRows
private theorem box27686_1_gram404_right_eq : splitChild? row27686Orientation.signs box27686_1_gram404_run0 0 0 1 10 (37896595626460) true = box27686_1_gram404_right := by decide +kernel

private def box27686_1_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram404_left.bind (run row27686Orientation.signs 7 0x637284a7765387a175a1a4716320))).map Grid.toRows)
private def box27686_1_gram405_run0 : Option (Grid 12) := box27686_1_gram405_run0Rows.map Grid.ofRows
private theorem box27686_1_gram405_run0_eq : (box27686_1_gram404_left.bind (run row27686Orientation.signs 7 0x637284a7765387a175a1a4716320)) = box27686_1_gram405_run0 := by decide +kernel

private theorem box27686_1_gram405_run : box27686_1_gram404_left.bind (run row27686Orientation.signs 7 0x637284a7765387a175a1a4716320) = box27686_1_gram405_run0 :=
  box27686_1_gram405_run0_eq

private def box27686_1_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram405_run0 0 0 3 7 (70578587032875) false).map Grid.toRows)
private def box27686_1_gram405_left : Option (Grid 12) := box27686_1_gram405_leftRows.map Grid.ofRows
private theorem box27686_1_gram405_left_eq : splitChild? row27686Orientation.signs box27686_1_gram405_run0 0 0 3 7 (70578587032875) false = box27686_1_gram405_left := by decide +kernel

private def box27686_1_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram405_run0 0 0 3 7 (70578587032875) true).map Grid.toRows)
private def box27686_1_gram405_right : Option (Grid 12) := box27686_1_gram405_rightRows.map Grid.ofRows
private theorem box27686_1_gram405_right_eq : splitChild? row27686Orientation.signs box27686_1_gram405_run0 0 0 3 7 (70578587032875) true = box27686_1_gram405_right := by decide +kernel

private def box27686_1_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram405_left.bind (run row27686Orientation.signs 32 0x31203287218782b6719491749783b283867382736372763287a163719180984063203210618781738073765363726072703287a184a140818490984021303210b3a88173217380737653a3717031))).map Grid.toRows)
private def box27686_1_gram406_run0 : Option (Grid 12) := box27686_1_gram406_run0Rows.map Grid.ofRows
private theorem box27686_1_gram406_run0_eq : (box27686_1_gram405_left.bind (run row27686Orientation.signs 32 0x31203287218782b6719491749783b283867382736372763287a163719180984063203210618781738073765363726072703287a184a140818490984021303210b3a88173217380737653a3717031)) = box27686_1_gram406_run0 := by decide +kernel

private def box27686_1_gram406_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram406_run0.bind (run row27686Orientation.signs 7 0x31203287218782b6719491749783))).map Grid.toRows)
private def box27686_1_gram406_run32 : Option (Grid 12) := box27686_1_gram406_run32Rows.map Grid.ofRows
private theorem box27686_1_gram406_run32_eq : (box27686_1_gram406_run0.bind (run row27686Orientation.signs 7 0x31203287218782b6719491749783)) = box27686_1_gram406_run32 := by decide +kernel

private theorem box27686_1_gram406_run : box27686_1_gram405_left.bind (run row27686Orientation.signs 39 0x31203287218782b6719491749783b283867382736372763287a163719180984063203210618781738073765363726072703287a184a140818490984021303210b3a88173217380737653a3717031) = box27686_1_gram406_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x31203287218782b6719491749783b283867382736372763287a163719180984063203210618781738073765363726072703287a184a140818490984021303210b3a88173217380737653a3717031 box27686_1_gram406_run0_eq (box27686_1_gram406_run32_eq)

def box27686_1_gram406 : Tree 12 := .close 39 0x31203287218782b6719491749783b283867382736372763287a163719180984063203210618781738073765363726072703287a184a140818490984021303210b3a88173217380737653a3717031
private theorem box27686_1_gram406_checked : box27686_1_gram406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram405_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram406_run (by decide +kernel)

private def box27686_1_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram405_right.bind (run row27686Orientation.signs 32 0x328782b6b27686736372763287a1b7816387b1848193b1836372763287a184a1321063b996b89174978384909180984086402130321064a581738073a6536372607287a154a1a4814081849084a140818490984021303210b3a8b7838173217380737653a3717031))).map Grid.toRows)
private def box27686_1_gram407_run0 : Option (Grid 12) := box27686_1_gram407_run0Rows.map Grid.ofRows
private theorem box27686_1_gram407_run0_eq : (box27686_1_gram405_right.bind (run row27686Orientation.signs 32 0x328782b6b27686736372763287a1b7816387b1848193b1836372763287a184a1321063b996b89174978384909180984086402130321064a581738073a6536372607287a154a1a4814081849084a140818490984021303210b3a8b7838173217380737653a3717031)) = box27686_1_gram407_run0 := by decide +kernel

private def box27686_1_gram407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram407_run0.bind (run row27686Orientation.signs 20 0x328782b6b27686736372763287a1b7816387b1848193b1836372763287a184a1321063b996b89174))).map Grid.toRows)
private def box27686_1_gram407_run32 : Option (Grid 12) := box27686_1_gram407_run32Rows.map Grid.ofRows
private theorem box27686_1_gram407_run32_eq : (box27686_1_gram407_run0.bind (run row27686Orientation.signs 20 0x328782b6b27686736372763287a1b7816387b1848193b1836372763287a184a1321063b996b89174)) = box27686_1_gram407_run32 := by decide +kernel

private theorem box27686_1_gram407_run : box27686_1_gram405_right.bind (run row27686Orientation.signs 52 0x328782b6b27686736372763287a1b7816387b1848193b1836372763287a184a1321063b996b89174978384909180984086402130321064a581738073a6536372607287a154a1a4814081849084a140818490984021303210b3a8b7838173217380737653a3717031) = box27686_1_gram407_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x328782b6b27686736372763287a1b7816387b1848193b1836372763287a184a1321063b996b89174978384909180984086402130321064a581738073a6536372607287a154a1a4814081849084a140818490984021303210b3a8b7838173217380737653a3717031 box27686_1_gram407_run0_eq (box27686_1_gram407_run32_eq)

def box27686_1_gram407 : Tree 12 := .close 52 0x328782b6b27686736372763287a1b7816387b1848193b1836372763287a184a1321063b996b89174978384909180984086402130321064a581738073a6536372607287a154a1a4814081849084a140818490984021303210b3a8b7838173217380737653a3717031
private theorem box27686_1_gram407_checked : box27686_1_gram407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram405_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram407_run (by decide +kernel)

def box27686_1_gram405 : Tree 12 := .split 7 0x637284a7765387a175a1a4716320 3 7 (70578587032875) box27686_1_gram406 box27686_1_gram407
private theorem box27686_1_gram405_checked : box27686_1_gram405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram404_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram405_run box27686_1_gram405_left_eq box27686_1_gram405_right_eq box27686_1_gram406_checked box27686_1_gram407_checked

private def box27686_1_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram404_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_1_gram408_run0 : Option (Grid 12) := box27686_1_gram408_run0Rows.map Grid.ofRows
private theorem box27686_1_gram408_run0_eq : (box27686_1_gram404_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_1_gram408_run0 := by decide +kernel

private theorem box27686_1_gram408_run : box27686_1_gram404_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_1_gram408_run0 :=
  box27686_1_gram408_run0_eq

private def box27686_1_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram408_run0 0 0 3 7 (70578587032875) false).map Grid.toRows)
private def box27686_1_gram408_left : Option (Grid 12) := box27686_1_gram408_leftRows.map Grid.ofRows
private theorem box27686_1_gram408_left_eq : splitChild? row27686Orientation.signs box27686_1_gram408_run0 0 0 3 7 (70578587032875) false = box27686_1_gram408_left := by decide +kernel

private def box27686_1_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram408_run0 0 0 3 7 (70578587032875) true).map Grid.toRows)
private def box27686_1_gram408_right : Option (Grid 12) := box27686_1_gram408_rightRows.map Grid.ofRows
private theorem box27686_1_gram408_right_eq : splitChild? row27686Orientation.signs box27686_1_gram408_run0 0 0 3 7 (70578587032875) true = box27686_1_gram408_right := by decide +kernel

private def box27686_1_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram408_left.bind (run row27686Orientation.signs 13 0x91802130321091749783807387a1983081738073703287a12173))).map Grid.toRows)
private def box27686_1_gram409_run0 : Option (Grid 12) := box27686_1_gram409_run0Rows.map Grid.ofRows
private theorem box27686_1_gram409_run0_eq : (box27686_1_gram408_left.bind (run row27686Orientation.signs 13 0x91802130321091749783807387a1983081738073703287a12173)) = box27686_1_gram409_run0 := by decide +kernel

private theorem box27686_1_gram409_run : box27686_1_gram408_left.bind (run row27686Orientation.signs 13 0x91802130321091749783807387a1983081738073703287a12173) = box27686_1_gram409_run0 :=
  box27686_1_gram409_run0_eq

private def box27686_1_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram409_run0 0 0 1 7 (-26020829667961) false).map Grid.toRows)
private def box27686_1_gram409_left : Option (Grid 12) := box27686_1_gram409_leftRows.map Grid.ofRows
private theorem box27686_1_gram409_left_eq : splitChild? row27686Orientation.signs box27686_1_gram409_run0 0 0 1 7 (-26020829667961) false = box27686_1_gram409_left := by decide +kernel

private def box27686_1_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram409_run0 0 0 1 7 (-26020829667961) true).map Grid.toRows)
private def box27686_1_gram409_right : Option (Grid 12) := box27686_1_gram409_rightRows.map Grid.ofRows
private theorem box27686_1_gram409_right_eq : splitChild? row27686Orientation.signs box27686_1_gram409_run0 0 0 1 7 (-26020829667961) true = box27686_1_gram409_right := by decide +kernel

private def box27686_1_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram409_left.bind (run row27686Orientation.signs 16 0x91749183817387a19781987197319180917497838173807387a1987197417031))).map Grid.toRows)
private def box27686_1_gram410_run0 : Option (Grid 12) := box27686_1_gram410_run0Rows.map Grid.ofRows
private theorem box27686_1_gram410_run0_eq : (box27686_1_gram409_left.bind (run row27686Orientation.signs 16 0x91749183817387a19781987197319180917497838173807387a1987197417031)) = box27686_1_gram410_run0 := by decide +kernel

private theorem box27686_1_gram410_run : box27686_1_gram409_left.bind (run row27686Orientation.signs 16 0x91749183817387a19781987197319180917497838173807387a1987197417031) = box27686_1_gram410_run0 :=
  box27686_1_gram410_run0_eq

def box27686_1_gram410 : Tree 12 := .close 16 0x91749183817387a19781987197319180917497838173807387a1987197417031
private theorem box27686_1_gram410_checked : box27686_1_gram410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram409_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram410_run (by decide +kernel)

private def box27686_1_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram409_right.bind (run row27686Orientation.signs 32 0x8162615261322130321063a882b6528686a5a6858265b283857382735273a653635287a185715371213063203210b3a8527381732173607275a1a37153717031))).map Grid.toRows)
private def box27686_1_gram411_run0 : Option (Grid 12) := box27686_1_gram411_run0Rows.map Grid.ofRows
private theorem box27686_1_gram411_run0_eq : (box27686_1_gram409_right.bind (run row27686Orientation.signs 32 0x8162615261322130321063a882b6528686a5a6858265b283857382735273a653635287a185715371213063203210b3a8527381732173607275a1a37153717031)) = box27686_1_gram411_run0 := by decide +kernel

private theorem box27686_1_gram411_run : box27686_1_gram409_right.bind (run row27686Orientation.signs 32 0x8162615261322130321063a882b6528686a5a6858265b283857382735273a653635287a185715371213063203210b3a8527381732173607275a1a37153717031) = box27686_1_gram411_run0 :=
  box27686_1_gram411_run0_eq

def box27686_1_gram411 : Tree 12 := .close 32 0x8162615261322130321063a882b6528686a5a6858265b283857382735273a653635287a185715371213063203210b3a8527381732173607275a1a37153717031
private theorem box27686_1_gram411_checked : box27686_1_gram411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram409_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram411_run (by decide +kernel)

def box27686_1_gram409 : Tree 12 := .split 13 0x91802130321091749783807387a1983081738073703287a12173 1 7 (-26020829667961) box27686_1_gram410 box27686_1_gram411
private theorem box27686_1_gram409_checked : box27686_1_gram409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram408_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram409_run box27686_1_gram409_left_eq box27686_1_gram409_right_eq box27686_1_gram410_checked box27686_1_gram411_checked

private def box27686_1_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram408_right.bind (run row27686Orientation.signs 4 0x60729830807387a1))).map Grid.toRows)
private def box27686_1_gram412_run0 : Option (Grid 12) := box27686_1_gram412_run0Rows.map Grid.ofRows
private theorem box27686_1_gram412_run0_eq : (box27686_1_gram408_right.bind (run row27686Orientation.signs 4 0x60729830807387a1)) = box27686_1_gram412_run0 := by decide +kernel

private theorem box27686_1_gram412_run : box27686_1_gram408_right.bind (run row27686Orientation.signs 4 0x60729830807387a1) = box27686_1_gram412_run0 :=
  box27686_1_gram412_run0_eq

private def box27686_1_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram412_run0 0 0 1 7 (-26020829667961) false).map Grid.toRows)
private def box27686_1_gram412_left : Option (Grid 12) := box27686_1_gram412_leftRows.map Grid.ofRows
private theorem box27686_1_gram412_left_eq : splitChild? row27686Orientation.signs box27686_1_gram412_run0 0 0 1 7 (-26020829667961) false = box27686_1_gram412_left := by decide +kernel

private def box27686_1_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram412_run0 0 0 1 7 (-26020829667961) true).map Grid.toRows)
private def box27686_1_gram412_right : Option (Grid 12) := box27686_1_gram412_rightRows.map Grid.ofRows
private theorem box27686_1_gram412_right_eq : splitChild? row27686Orientation.signs box27686_1_gram412_run0 0 0 1 7 (-26020829667961) true = box27686_1_gram412_right := by decide +kernel

private def box27686_1_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram412_left.bind (run row27686Orientation.signs 23 0x8741849071948193978391838173807387a184a14081987190318490918084a7917497838173807387a1a4717031))).map Grid.toRows)
private def box27686_1_gram413_run0 : Option (Grid 12) := box27686_1_gram413_run0Rows.map Grid.ofRows
private theorem box27686_1_gram413_run0_eq : (box27686_1_gram412_left.bind (run row27686Orientation.signs 23 0x8741849071948193978391838173807387a184a14081987190318490918084a7917497838173807387a1a4717031)) = box27686_1_gram413_run0 := by decide +kernel

private theorem box27686_1_gram413_run : box27686_1_gram412_left.bind (run row27686Orientation.signs 23 0x8741849071948193978391838173807387a184a14081987190318490918084a7917497838173807387a1a4717031) = box27686_1_gram413_run0 :=
  box27686_1_gram413_run0_eq

def box27686_1_gram413 : Tree 12 := .close 23 0x8741849071948193978391838173807387a184a14081987190318490918084a7917497838173807387a1a4717031
private theorem box27686_1_gram413_checked : box27686_1_gram413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram412_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram413_run (by decide +kernel)

private def box27686_1_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram412_right.bind (run row27686Orientation.signs 26 0x81766175763263a886a5a685a65363526320321085735273607287a1857153712130321081732173765375a1a371537170316320))).map Grid.toRows)
private def box27686_1_gram414_run0 : Option (Grid 12) := box27686_1_gram414_run0Rows.map Grid.ofRows
private theorem box27686_1_gram414_run0_eq : (box27686_1_gram412_right.bind (run row27686Orientation.signs 26 0x81766175763263a886a5a685a65363526320321085735273607287a1857153712130321081732173765375a1a371537170316320)) = box27686_1_gram414_run0 := by decide +kernel

private theorem box27686_1_gram414_run : box27686_1_gram412_right.bind (run row27686Orientation.signs 26 0x81766175763263a886a5a685a65363526320321085735273607287a1857153712130321081732173765375a1a371537170316320) = box27686_1_gram414_run0 :=
  box27686_1_gram414_run0_eq

def box27686_1_gram414 : Tree 12 := .close 26 0x81766175763263a886a5a685a65363526320321085735273607287a1857153712130321081732173765375a1a371537170316320
private theorem box27686_1_gram414_checked : box27686_1_gram414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram412_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram414_run (by decide +kernel)

def box27686_1_gram412 : Tree 12 := .split 4 0x60729830807387a1 1 7 (-26020829667961) box27686_1_gram413 box27686_1_gram414
private theorem box27686_1_gram412_checked : box27686_1_gram412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram408_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram412_run box27686_1_gram412_left_eq box27686_1_gram412_right_eq box27686_1_gram413_checked box27686_1_gram414_checked

def box27686_1_gram408 : Tree 12 := .split 1 0x75a1 3 7 (70578587032875) box27686_1_gram409 box27686_1_gram412
private theorem box27686_1_gram408_checked : box27686_1_gram408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram404_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram408_run box27686_1_gram408_left_eq box27686_1_gram408_right_eq box27686_1_gram409_checked box27686_1_gram412_checked

def box27686_1_gram404 : Tree 12 := .split 9 0x213032102130321021732130321021738471 1 10 (37896595626460) box27686_1_gram405 box27686_1_gram408
private theorem box27686_1_gram404_checked : box27686_1_gram404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram402_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram404_run box27686_1_gram404_left_eq box27686_1_gram404_right_eq box27686_1_gram405_checked box27686_1_gram408_checked

def box27686_1_gram402 : Tree 12 := .split 2 0x32707031 1 7 (-37896595626460) box27686_1_gram403 box27686_1_gram404
private theorem box27686_1_gram402_checked : box27686_1_gram402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram401_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram402_run box27686_1_gram402_left_eq box27686_1_gram402_right_eq box27686_1_gram403_checked box27686_1_gram404_checked

private def box27686_1_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram401_right.bind (run row27686Orientation.signs 2 0x84934371))).map Grid.toRows)
private def box27686_1_gram415_run0 : Option (Grid 12) := box27686_1_gram415_run0Rows.map Grid.ofRows
private theorem box27686_1_gram415_run0_eq : (box27686_1_gram401_right.bind (run row27686Orientation.signs 2 0x84934371)) = box27686_1_gram415_run0 := by decide +kernel

private theorem box27686_1_gram415_run : box27686_1_gram401_right.bind (run row27686Orientation.signs 2 0x84934371) = box27686_1_gram415_run0 :=
  box27686_1_gram415_run0_eq

private def box27686_1_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram415_run0 0 0 1 7 (-37896595626460) false).map Grid.toRows)
private def box27686_1_gram415_left : Option (Grid 12) := box27686_1_gram415_leftRows.map Grid.ofRows
private theorem box27686_1_gram415_left_eq : splitChild? row27686Orientation.signs box27686_1_gram415_run0 0 0 1 7 (-37896595626460) false = box27686_1_gram415_left := by decide +kernel

private def box27686_1_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram415_run0 0 0 1 7 (-37896595626460) true).map Grid.toRows)
private def box27686_1_gram415_right : Option (Grid 12) := box27686_1_gram415_rightRows.map Grid.ofRows
private theorem box27686_1_gram415_right_eq : splitChild? row27686Orientation.signs box27686_1_gram415_run0 0 0 1 7 (-37896595626460) true = box27686_1_gram415_right := by decide +kernel

private def box27686_1_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram415_left.bind (run row27686Orientation.signs 8 0x81748490984084a7807387a1a4717031))).map Grid.toRows)
private def box27686_1_gram416_run0 : Option (Grid 12) := box27686_1_gram416_run0Rows.map Grid.ofRows
private theorem box27686_1_gram416_run0_eq : (box27686_1_gram415_left.bind (run row27686Orientation.signs 8 0x81748490984084a7807387a1a4717031)) = box27686_1_gram416_run0 := by decide +kernel

private theorem box27686_1_gram416_run : box27686_1_gram415_left.bind (run row27686Orientation.signs 8 0x81748490984084a7807387a1a4717031) = box27686_1_gram416_run0 :=
  box27686_1_gram416_run0_eq

def box27686_1_gram416 : Tree 12 := .close 8 0x81748490984084a7807387a1a4717031
private theorem box27686_1_gram416_checked : box27686_1_gram416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram415_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram416_run (by decide +kernel)

private theorem box27686_1_gram417_run : box27686_1_gram415_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram415_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram415_right

private def box27686_1_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram415_right 0 0 1 10 (37896595626460) false).map Grid.toRows)
private def box27686_1_gram417_left : Option (Grid 12) := box27686_1_gram417_leftRows.map Grid.ofRows
private theorem box27686_1_gram417_left_eq : splitChild? row27686Orientation.signs box27686_1_gram415_right 0 0 1 10 (37896595626460) false = box27686_1_gram417_left := by decide +kernel

private def box27686_1_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram415_right 0 0 1 10 (37896595626460) true).map Grid.toRows)
private def box27686_1_gram417_right : Option (Grid 12) := box27686_1_gram417_rightRows.map Grid.ofRows
private theorem box27686_1_gram417_right_eq : splitChild? row27686Orientation.signs box27686_1_gram415_right 0 0 1 10 (37896595626460) true = box27686_1_gram417_right := by decide +kernel

private def box27686_1_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram417_left.bind (run row27686Orientation.signs 32 0x7653637240818490439091803270984084a154a1a48170818490807376536372708140818490327098408073765384a17081632084a781738073607287a170818173807387a175a1a471))).map Grid.toRows)
private def box27686_1_gram418_run0 : Option (Grid 12) := box27686_1_gram418_run0Rows.map Grid.ofRows
private theorem box27686_1_gram418_run0_eq : (box27686_1_gram417_left.bind (run row27686Orientation.signs 32 0x7653637240818490439091803270984084a154a1a48170818490807376536372708140818490327098408073765384a17081632084a781738073607287a170818173807387a175a1a471)) = box27686_1_gram418_run0 := by decide +kernel

private def box27686_1_gram418_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram418_run0.bind (run row27686Orientation.signs 5 0x76536372408184904390))).map Grid.toRows)
private def box27686_1_gram418_run32 : Option (Grid 12) := box27686_1_gram418_run32Rows.map Grid.ofRows
private theorem box27686_1_gram418_run32_eq : (box27686_1_gram418_run0.bind (run row27686Orientation.signs 5 0x76536372408184904390)) = box27686_1_gram418_run32 := by decide +kernel

private theorem box27686_1_gram418_run : box27686_1_gram417_left.bind (run row27686Orientation.signs 37 0x7653637240818490439091803270984084a154a1a48170818490807376536372708140818490327098408073765384a17081632084a781738073607287a170818173807387a175a1a471) = box27686_1_gram418_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x7653637240818490439091803270984084a154a1a48170818490807376536372708140818490327098408073765384a17081632084a781738073607287a170818173807387a175a1a471 box27686_1_gram418_run0_eq (box27686_1_gram418_run32_eq)

private def box27686_1_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram418_run32 0 0 3 7 (94865629216979) false).map Grid.toRows)
private def box27686_1_gram418_left : Option (Grid 12) := box27686_1_gram418_leftRows.map Grid.ofRows
private theorem box27686_1_gram418_left_eq : splitChild? row27686Orientation.signs box27686_1_gram418_run32 0 0 3 7 (94865629216979) false = box27686_1_gram418_left := by decide +kernel

private def box27686_1_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram418_run32 0 0 3 7 (94865629216979) true).map Grid.toRows)
private def box27686_1_gram418_right : Option (Grid 12) := box27686_1_gram418_rightRows.map Grid.ofRows
private theorem box27686_1_gram418_right_eq : splitChild? row27686Orientation.signs box27686_1_gram418_run32 0 0 3 7 (94865629216979) true = box27686_1_gram418_right := by decide +kernel

private def box27686_1_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram418_left.bind (run row27686Orientation.signs 16 0x7653637240818490327098407653637284a17081817380737653637270313270))).map Grid.toRows)
private def box27686_1_gram419_run0 : Option (Grid 12) := box27686_1_gram419_run0Rows.map Grid.ofRows
private theorem box27686_1_gram419_run0_eq : (box27686_1_gram418_left.bind (run row27686Orientation.signs 16 0x7653637240818490327098407653637284a17081817380737653637270313270)) = box27686_1_gram419_run0 := by decide +kernel

private theorem box27686_1_gram419_run : box27686_1_gram418_left.bind (run row27686Orientation.signs 16 0x7653637240818490327098407653637284a17081817380737653637270313270) = box27686_1_gram419_run0 :=
  box27686_1_gram419_run0_eq

private def box27686_1_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram419_run0 0 0 1 7 (-26020829667961) false).map Grid.toRows)
private def box27686_1_gram419_left : Option (Grid 12) := box27686_1_gram419_leftRows.map Grid.ofRows
private theorem box27686_1_gram419_left_eq : splitChild? row27686Orientation.signs box27686_1_gram419_run0 0 0 1 7 (-26020829667961) false = box27686_1_gram419_left := by decide +kernel

private def box27686_1_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram419_run0 0 0 1 7 (-26020829667961) true).map Grid.toRows)
private def box27686_1_gram419_right : Option (Grid 12) := box27686_1_gram419_rightRows.map Grid.ofRows
private theorem box27686_1_gram419_right_eq : splitChild? row27686Orientation.signs box27686_1_gram419_run0 0 0 1 7 (-26020829667961) true = box27686_1_gram419_right := by decide +kernel

private def box27686_1_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram419_left.bind (run row27686Orientation.signs 3 0xa481a4718471))).map Grid.toRows)
private def box27686_1_gram420_run0 : Option (Grid 12) := box27686_1_gram420_run0Rows.map Grid.ofRows
private theorem box27686_1_gram420_run0_eq : (box27686_1_gram419_left.bind (run row27686Orientation.signs 3 0xa481a4718471)) = box27686_1_gram420_run0 := by decide +kernel

private theorem box27686_1_gram420_run : box27686_1_gram419_left.bind (run row27686Orientation.signs 3 0xa481a4718471) = box27686_1_gram420_run0 :=
  box27686_1_gram420_run0_eq

def box27686_1_gram420 : Tree 12 := .close 3 0xa481a4718471
private theorem box27686_1_gram420_checked : box27686_1_gram420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram419_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram420_run (by decide +kernel)

private def box27686_1_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram419_right.bind (run row27686Orientation.signs 32 0x82b68273b253537186403210b398b586528664a5a653637240818541984086402130321064a585738273527321738073a653607287a175a184a1a4715471a371537175417031))).map Grid.toRows)
private def box27686_1_gram421_run0 : Option (Grid 12) := box27686_1_gram421_run0Rows.map Grid.ofRows
private theorem box27686_1_gram421_run0_eq : (box27686_1_gram419_right.bind (run row27686Orientation.signs 32 0x82b68273b253537186403210b398b586528664a5a653637240818541984086402130321064a585738273527321738073a653607287a175a184a1a4715471a371537175417031)) = box27686_1_gram421_run0 := by decide +kernel

private def box27686_1_gram421_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram421_run0.bind (run row27686Orientation.signs 3 0x82b68273b253))).map Grid.toRows)
private def box27686_1_gram421_run32 : Option (Grid 12) := box27686_1_gram421_run32Rows.map Grid.ofRows
private theorem box27686_1_gram421_run32_eq : (box27686_1_gram421_run0.bind (run row27686Orientation.signs 3 0x82b68273b253)) = box27686_1_gram421_run32 := by decide +kernel

private theorem box27686_1_gram421_run : box27686_1_gram419_right.bind (run row27686Orientation.signs 35 0x82b68273b253537186403210b398b586528664a5a653637240818541984086402130321064a585738273527321738073a653607287a175a184a1a4715471a371537175417031) = box27686_1_gram421_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x82b68273b253537186403210b398b586528664a5a653637240818541984086402130321064a585738273527321738073a653607287a175a184a1a4715471a371537175417031 box27686_1_gram421_run0_eq (box27686_1_gram421_run32_eq)

def box27686_1_gram421 : Tree 12 := .close 35 0x82b68273b253537186403210b398b586528664a5a653637240818541984086402130321064a585738273527321738073a653607287a175a184a1a4715471a371537175417031
private theorem box27686_1_gram421_checked : box27686_1_gram421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram419_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram421_run (by decide +kernel)

def box27686_1_gram419 : Tree 12 := .split 16 0x7653637240818490327098407653637284a17081817380737653637270313270 1 7 (-26020829667961) box27686_1_gram420 box27686_1_gram421
private theorem box27686_1_gram419_checked : box27686_1_gram419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram418_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram419_run box27686_1_gram419_left_eq box27686_1_gram419_right_eq box27686_1_gram420_checked box27686_1_gram421_checked

private def box27686_1_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram418_right.bind (run row27686Orientation.signs 32 0x864086b996b898b664a56072763254a1a481a69084909650864086b963b996b8b39864a5a9749783a65350436372607284a154a150a1a481a08170814081954198319031803184904390327096508640438764a5918381738073765350436372607287a184a154a150a1a481a0817081408195419831903180318490327098404387a98391838173a073807376536372a37170313270))).map Grid.toRows)
private def box27686_1_gram422_run0 : Option (Grid 12) := box27686_1_gram422_run0Rows.map Grid.ofRows
private theorem box27686_1_gram422_run0_eq : (box27686_1_gram418_right.bind (run row27686Orientation.signs 32 0x864086b996b898b664a56072763254a1a481a69084909650864086b963b996b8b39864a5a9749783a65350436372607284a154a150a1a481a08170814081954198319031803184904390327096508640438764a5918381738073765350436372607287a184a154a150a1a481a0817081408195419831903180318490327098404387a98391838173a073807376536372a37170313270)) = box27686_1_gram422_run0 := by decide +kernel

private def box27686_1_gram422_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram422_run0.bind (run row27686Orientation.signs 32 0x864086b996b898b664a56072763254a1a481a69084909650864086b963b996b8b39864a5a9749783a65350436372607284a154a150a1a481a08170814081954198319031803184904390327096508640438764a59183))).map Grid.toRows)
private def box27686_1_gram422_run32 : Option (Grid 12) := box27686_1_gram422_run32Rows.map Grid.ofRows
private theorem box27686_1_gram422_run32_eq : (box27686_1_gram422_run0.bind (run row27686Orientation.signs 32 0x864086b996b898b664a56072763254a1a481a69084909650864086b963b996b8b39864a5a9749783a65350436372607284a154a150a1a481a08170814081954198319031803184904390327096508640438764a59183)) = box27686_1_gram422_run32 := by decide +kernel

private def box27686_1_gram422_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram422_run32.bind (run row27686Orientation.signs 11 0x864086b996b898b664a56072763254a1a481a6908490))).map Grid.toRows)
private def box27686_1_gram422_run64 : Option (Grid 12) := box27686_1_gram422_run64Rows.map Grid.ofRows
private theorem box27686_1_gram422_run64_eq : (box27686_1_gram422_run32.bind (run row27686Orientation.signs 11 0x864086b996b898b664a56072763254a1a481a6908490)) = box27686_1_gram422_run64 := by decide +kernel

private theorem box27686_1_gram422_run : box27686_1_gram418_right.bind (run row27686Orientation.signs 75 0x864086b996b898b664a56072763254a1a481a69084909650864086b963b996b8b39864a5a9749783a65350436372607284a154a150a1a481a08170814081954198319031803184904390327096508640438764a5918381738073765350436372607287a184a154a150a1a481a0817081408195419831903180318490327098404387a98391838173a073807376536372a37170313270) = box27686_1_gram422_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x864086b996b898b664a56072763254a1a481a69084909650864086b963b996b8b39864a5a9749783a65350436372607284a154a150a1a481a08170814081954198319031803184904390327096508640438764a5918381738073765350436372607287a184a154a150a1a481a0817081408195419831903180318490327098404387a98391838173a073807376536372a37170313270 box27686_1_gram422_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x864086b996b898b664a56072763254a1a481a69084909650864086b963b996b8b39864a5a9749783a65350436372607284a154a150a1a481a08170814081954198319031803184904390327096508640438764a59183 box27686_1_gram422_run32_eq (box27686_1_gram422_run64_eq))

def box27686_1_gram422 : Tree 12 := .close 75 0x864086b996b898b664a56072763254a1a481a69084909650864086b963b996b8b39864a5a9749783a65350436372607284a154a150a1a481a08170814081954198319031803184904390327096508640438764a5918381738073765350436372607287a184a154a150a1a481a0817081408195419831903180318490327098404387a98391838173a073807376536372a37170313270
private theorem box27686_1_gram422_checked : box27686_1_gram422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram418_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram422_run (by decide +kernel)

def box27686_1_gram418 : Tree 12 := .split 37 0x7653637240818490439091803270984084a154a1a48170818490807376536372708140818490327098408073765384a17081632084a781738073607287a170818173807387a175a1a471 3 7 (94865629216979) box27686_1_gram419 box27686_1_gram422
private theorem box27686_1_gram418_checked : box27686_1_gram418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram417_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram418_run box27686_1_gram418_left_eq box27686_1_gram418_right_eq box27686_1_gram419_checked box27686_1_gram422_checked

private theorem box27686_1_gram423_run : box27686_1_gram417_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram417_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram417_right

private def box27686_1_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram417_right 0 0 3 7 (94865629216979) false).map Grid.toRows)
private def box27686_1_gram423_left : Option (Grid 12) := box27686_1_gram423_leftRows.map Grid.ofRows
private theorem box27686_1_gram423_left_eq : splitChild? row27686Orientation.signs box27686_1_gram417_right 0 0 3 7 (94865629216979) false = box27686_1_gram423_left := by decide +kernel

private def box27686_1_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram417_right 0 0 3 7 (94865629216979) true).map Grid.toRows)
private def box27686_1_gram423_right : Option (Grid 12) := box27686_1_gram423_rightRows.map Grid.ofRows
private theorem box27686_1_gram423_right_eq : splitChild? row27686Orientation.signs box27686_1_gram417_right 0 0 3 7 (94865629216979) true = box27686_1_gram423_right := by decide +kernel

private def box27686_1_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram423_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_1_gram424_run0 : Option (Grid 12) := box27686_1_gram424_run0Rows.map Grid.ofRows
private theorem box27686_1_gram424_run0_eq : (box27686_1_gram423_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_1_gram424_run0 := by decide +kernel

private theorem box27686_1_gram424_run : box27686_1_gram423_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_1_gram424_run0 :=
  box27686_1_gram424_run0_eq

private def box27686_1_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram424_run0 0 0 1 7 (-26020829667961) false).map Grid.toRows)
private def box27686_1_gram424_left : Option (Grid 12) := box27686_1_gram424_leftRows.map Grid.ofRows
private theorem box27686_1_gram424_left_eq : splitChild? row27686Orientation.signs box27686_1_gram424_run0 0 0 1 7 (-26020829667961) false = box27686_1_gram424_left := by decide +kernel

private def box27686_1_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram424_run0 0 0 1 7 (-26020829667961) true).map Grid.toRows)
private def box27686_1_gram424_right : Option (Grid 12) := box27686_1_gram424_rightRows.map Grid.ofRows
private theorem box27686_1_gram424_right_eq : splitChild? row27686Orientation.signs box27686_1_gram424_run0 0 0 1 7 (-26020829667961) true = box27686_1_gram424_right := by decide +kernel

private def box27686_1_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram424_left.bind (run row27686Orientation.signs 18 0x874184908174817387a184a140318490984084a743a78173807387a1a471a37143717031))).map Grid.toRows)
private def box27686_1_gram425_run0 : Option (Grid 12) := box27686_1_gram425_run0Rows.map Grid.ofRows
private theorem box27686_1_gram425_run0_eq : (box27686_1_gram424_left.bind (run row27686Orientation.signs 18 0x874184908174817387a184a140318490984084a743a78173807387a1a471a37143717031)) = box27686_1_gram425_run0 := by decide +kernel

private theorem box27686_1_gram425_run : box27686_1_gram424_left.bind (run row27686Orientation.signs 18 0x874184908174817387a184a140318490984084a743a78173807387a1a471a37143717031) = box27686_1_gram425_run0 :=
  box27686_1_gram425_run0_eq

def box27686_1_gram425 : Tree 12 := .close 18 0x874184908174817387a184a140318490984084a743a78173807387a1a471a37143717031
private theorem box27686_1_gram425_checked : box27686_1_gram425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram424_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram425_run (by decide +kernel)

private def box27686_1_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram424_right.bind (run row27686Orientation.signs 24 0x76536320607232107653213063203210607221303210765321306320321060725371213032102173765375a170316320))).map Grid.toRows)
private def box27686_1_gram426_run0 : Option (Grid 12) := box27686_1_gram426_run0Rows.map Grid.ofRows
private theorem box27686_1_gram426_run0_eq : (box27686_1_gram424_right.bind (run row27686Orientation.signs 24 0x76536320607232107653213063203210607221303210765321306320321060725371213032102173765375a170316320)) = box27686_1_gram426_run0 := by decide +kernel

private theorem box27686_1_gram426_run : box27686_1_gram424_right.bind (run row27686Orientation.signs 24 0x76536320607232107653213063203210607221303210765321306320321060725371213032102173765375a170316320) = box27686_1_gram426_run0 :=
  box27686_1_gram426_run0_eq

private def box27686_1_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram426_run0 0 0 1 10 (49772361584959) false).map Grid.toRows)
private def box27686_1_gram426_left : Option (Grid 12) := box27686_1_gram426_leftRows.map Grid.ofRows
private theorem box27686_1_gram426_left_eq : splitChild? row27686Orientation.signs box27686_1_gram426_run0 0 0 1 10 (49772361584959) false = box27686_1_gram426_left := by decide +kernel

private def box27686_1_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram426_run0 0 0 1 10 (49772361584959) true).map Grid.toRows)
private def box27686_1_gram426_right : Option (Grid 12) := box27686_1_gram426_rightRows.map Grid.ofRows
private theorem box27686_1_gram426_right_eq : splitChild? row27686Orientation.signs box27686_1_gram426_run0 0 0 1 10 (49772361584959) true = box27686_1_gram426_right := by decide +kernel

private def box27686_1_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram426_left.bind (run row27686Orientation.signs 17 0x81766175763263a886a5a685a653635285a15371632085735273607287a175a1a371))).map Grid.toRows)
private def box27686_1_gram427_run0 : Option (Grid 12) := box27686_1_gram427_run0Rows.map Grid.ofRows
private theorem box27686_1_gram427_run0_eq : (box27686_1_gram426_left.bind (run row27686Orientation.signs 17 0x81766175763263a886a5a685a653635285a15371632085735273607287a175a1a371)) = box27686_1_gram427_run0 := by decide +kernel

private theorem box27686_1_gram427_run : box27686_1_gram426_left.bind (run row27686Orientation.signs 17 0x81766175763263a886a5a685a653635285a15371632085735273607287a175a1a371) = box27686_1_gram427_run0 :=
  box27686_1_gram427_run0_eq

def box27686_1_gram427 : Tree 12 := .close 17 0x81766175763263a886a5a685a653635285a15371632085735273607287a175a1a371
private theorem box27686_1_gram427_checked : box27686_1_gram427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram426_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram427_run (by decide +kernel)

private def box27686_1_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram426_right.bind (run row27686Orientation.signs 20 0x8265867385738273527375635263763263a886a5a6858573a653635285715371527387a175a1a371))).map Grid.toRows)
private def box27686_1_gram428_run0 : Option (Grid 12) := box27686_1_gram428_run0Rows.map Grid.ofRows
private theorem box27686_1_gram428_run0_eq : (box27686_1_gram426_right.bind (run row27686Orientation.signs 20 0x8265867385738273527375635263763263a886a5a6858573a653635285715371527387a175a1a371)) = box27686_1_gram428_run0 := by decide +kernel

private theorem box27686_1_gram428_run : box27686_1_gram426_right.bind (run row27686Orientation.signs 20 0x8265867385738273527375635263763263a886a5a6858573a653635285715371527387a175a1a371) = box27686_1_gram428_run0 :=
  box27686_1_gram428_run0_eq

def box27686_1_gram428 : Tree 12 := .close 20 0x8265867385738273527375635263763263a886a5a6858573a653635285715371527387a175a1a371
private theorem box27686_1_gram428_checked : box27686_1_gram428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram426_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram428_run (by decide +kernel)

def box27686_1_gram426 : Tree 12 := .split 24 0x76536320607232107653213063203210607221303210765321306320321060725371213032102173765375a170316320 1 10 (49772361584959) box27686_1_gram427 box27686_1_gram428
private theorem box27686_1_gram426_checked : box27686_1_gram426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram424_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram426_run box27686_1_gram426_left_eq box27686_1_gram426_right_eq box27686_1_gram427_checked box27686_1_gram428_checked

def box27686_1_gram424 : Tree 12 := .split 2 0x32707031 1 7 (-26020829667961) box27686_1_gram425 box27686_1_gram426
private theorem box27686_1_gram424_checked : box27686_1_gram424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram423_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram424_run box27686_1_gram424_left_eq box27686_1_gram424_right_eq box27686_1_gram425_checked box27686_1_gram426_checked

private def box27686_1_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram423_right.bind (run row27686Orientation.signs 11 0x817387a1408184909180983084738173807387a17031))).map Grid.toRows)
private def box27686_1_gram429_run0 : Option (Grid 12) := box27686_1_gram429_run0Rows.map Grid.ofRows
private theorem box27686_1_gram429_run0_eq : (box27686_1_gram423_right.bind (run row27686Orientation.signs 11 0x817387a1408184909180983084738173807387a17031)) = box27686_1_gram429_run0 := by decide +kernel

private theorem box27686_1_gram429_run : box27686_1_gram423_right.bind (run row27686Orientation.signs 11 0x817387a1408184909180983084738173807387a17031) = box27686_1_gram429_run0 :=
  box27686_1_gram429_run0_eq

private def box27686_1_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram429_run0 0 0 1 7 (-26020829667961) false).map Grid.toRows)
private def box27686_1_gram429_left : Option (Grid 12) := box27686_1_gram429_leftRows.map Grid.ofRows
private theorem box27686_1_gram429_left_eq : splitChild? row27686Orientation.signs box27686_1_gram429_run0 0 0 1 7 (-26020829667961) false = box27686_1_gram429_left := by decide +kernel

private def box27686_1_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram429_run0 0 0 1 7 (-26020829667961) true).map Grid.toRows)
private def box27686_1_gram429_right : Option (Grid 12) := box27686_1_gram429_rightRows.map Grid.ofRows
private theorem box27686_1_gram429_right_eq : splitChild? row27686Orientation.signs box27686_1_gram429_run0 0 0 1 7 (-26020829667961) true = box27686_1_gram429_right := by decide +kernel

private def box27686_1_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram429_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490))).map Grid.toRows)
private def box27686_1_gram430_run0 : Option (Grid 12) := box27686_1_gram430_run0Rows.map Grid.ofRows
private theorem box27686_1_gram430_run0_eq : (box27686_1_gram429_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490)) = box27686_1_gram430_run0 := by decide +kernel

private theorem box27686_1_gram430_run : box27686_1_gram429_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490) = box27686_1_gram430_run0 :=
  box27686_1_gram430_run0_eq

def box27686_1_gram430 : Tree 12 := .close 6 0x8174817387a184a1a4718490
private theorem box27686_1_gram430_checked : box27686_1_gram430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram429_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram430_run (by decide +kernel)

private def box27686_1_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram429_right.bind (run row27686Orientation.signs 22 0x765363206072765363206072765364518490632040818571547153713270a0738073607275a184a1a4717031))).map Grid.toRows)
private def box27686_1_gram431_run0 : Option (Grid 12) := box27686_1_gram431_run0Rows.map Grid.ofRows
private theorem box27686_1_gram431_run0_eq : (box27686_1_gram429_right.bind (run row27686Orientation.signs 22 0x765363206072765363206072765364518490632040818571547153713270a0738073607275a184a1a4717031)) = box27686_1_gram431_run0 := by decide +kernel

private theorem box27686_1_gram431_run : box27686_1_gram429_right.bind (run row27686Orientation.signs 22 0x765363206072765363206072765364518490632040818571547153713270a0738073607275a184a1a4717031) = box27686_1_gram431_run0 :=
  box27686_1_gram431_run0_eq

private def box27686_1_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram431_run0 0 0 1 10 (49772361584959) false).map Grid.toRows)
private def box27686_1_gram431_left : Option (Grid 12) := box27686_1_gram431_leftRows.map Grid.ofRows
private theorem box27686_1_gram431_left_eq : splitChild? row27686Orientation.signs box27686_1_gram431_run0 0 0 1 10 (49772361584959) false = box27686_1_gram431_left := by decide +kernel

private def box27686_1_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram431_run0 0 0 1 10 (49772361584959) true).map Grid.toRows)
private def box27686_1_gram431_right : Option (Grid 12) := box27686_1_gram431_rightRows.map Grid.ofRows
private theorem box27686_1_gram431_right_eq : splitChild? row27686Orientation.signs box27686_1_gram431_run0 0 0 1 10 (49772361584959) true = box27686_1_gram431_right := by decide +kernel

private def box27686_1_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram431_left.bind (run row27686Orientation.signs 32 0x98b6867596536352763295416370762063b960a996b8b3985286a6858265a97497839183857382735273817353719840864064a5a983a0738073a65387a185a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_1_gram432_run0 : Option (Grid 12) := box27686_1_gram432_run0Rows.map Grid.ofRows
private theorem box27686_1_gram432_run0_eq : (box27686_1_gram431_left.bind (run row27686Orientation.signs 32 0x98b6867596536352763295416370762063b960a996b8b3985286a6858265a97497839183857382735273817353719840864064a5a983a0738073a65387a185a175a184a154a1a471a371)) = box27686_1_gram432_run0 := by decide +kernel

private def box27686_1_gram432_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram432_run0.bind (run row27686Orientation.signs 5 0x98b68675965363527632))).map Grid.toRows)
private def box27686_1_gram432_run32 : Option (Grid 12) := box27686_1_gram432_run32Rows.map Grid.ofRows
private theorem box27686_1_gram432_run32_eq : (box27686_1_gram432_run0.bind (run row27686Orientation.signs 5 0x98b68675965363527632)) = box27686_1_gram432_run32 := by decide +kernel

private theorem box27686_1_gram432_run : box27686_1_gram431_left.bind (run row27686Orientation.signs 37 0x98b6867596536352763295416370762063b960a996b8b3985286a6858265a97497839183857382735273817353719840864064a5a983a0738073a65387a185a175a184a154a1a471a371) = box27686_1_gram432_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x98b6867596536352763295416370762063b960a996b8b3985286a6858265a97497839183857382735273817353719840864064a5a983a0738073a65387a185a175a184a154a1a471a371 box27686_1_gram432_run0_eq (box27686_1_gram432_run32_eq)

def box27686_1_gram432 : Tree 12 := .close 37 0x98b6867596536352763295416370762063b960a996b8b3985286a6858265a97497839183857382735273817353719840864064a5a983a0738073a65387a185a175a184a154a1a471a371
private theorem box27686_1_gram432_checked : box27686_1_gram432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram431_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram432_run (by decide +kernel)

private def box27686_1_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram431_right.bind (run row27686Orientation.signs 32 0x98b69675867576326370762060a996b863a8a685a9749783975360729541a6909840864096b8a974978391837653607287a185a184a1a08140815471537164519840864064a561a5a685a983857381738073a6537653607287a185a175a184a154a1a471a3718640))).map Grid.toRows)
private def box27686_1_gram433_run0 : Option (Grid 12) := box27686_1_gram433_run0Rows.map Grid.ofRows
private theorem box27686_1_gram433_run0_eq : (box27686_1_gram431_right.bind (run row27686Orientation.signs 32 0x98b69675867576326370762060a996b863a8a685a9749783975360729541a6909840864096b8a974978391837653607287a185a184a1a08140815471537164519840864064a561a5a685a983857381738073a6537653607287a185a175a184a154a1a471a3718640)) = box27686_1_gram433_run0 := by decide +kernel

private def box27686_1_gram433_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram433_run0.bind (run row27686Orientation.signs 20 0x98b69675867576326370762060a996b863a8a685a9749783975360729541a6909840864096b8a974))).map Grid.toRows)
private def box27686_1_gram433_run32 : Option (Grid 12) := box27686_1_gram433_run32Rows.map Grid.ofRows
private theorem box27686_1_gram433_run32_eq : (box27686_1_gram433_run0.bind (run row27686Orientation.signs 20 0x98b69675867576326370762060a996b863a8a685a9749783975360729541a6909840864096b8a974)) = box27686_1_gram433_run32 := by decide +kernel

private theorem box27686_1_gram433_run : box27686_1_gram431_right.bind (run row27686Orientation.signs 52 0x98b69675867576326370762060a996b863a8a685a9749783975360729541a6909840864096b8a974978391837653607287a185a184a1a08140815471537164519840864064a561a5a685a983857381738073a6537653607287a185a175a184a154a1a471a3718640) = box27686_1_gram433_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x98b69675867576326370762060a996b863a8a685a9749783975360729541a6909840864096b8a974978391837653607287a185a184a1a08140815471537164519840864064a561a5a685a983857381738073a6537653607287a185a175a184a154a1a471a3718640 box27686_1_gram433_run0_eq (box27686_1_gram433_run32_eq)

def box27686_1_gram433 : Tree 12 := .close 52 0x98b69675867576326370762060a996b863a8a685a9749783975360729541a6909840864096b8a974978391837653607287a185a184a1a08140815471537164519840864064a561a5a685a983857381738073a6537653607287a185a175a184a154a1a471a3718640
private theorem box27686_1_gram433_checked : box27686_1_gram433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram431_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram433_run (by decide +kernel)

def box27686_1_gram431 : Tree 12 := .split 22 0x765363206072765363206072765364518490632040818571547153713270a0738073607275a184a1a4717031 1 10 (49772361584959) box27686_1_gram432 box27686_1_gram433
private theorem box27686_1_gram431_checked : box27686_1_gram431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram429_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram431_run box27686_1_gram431_left_eq box27686_1_gram431_right_eq box27686_1_gram432_checked box27686_1_gram433_checked

def box27686_1_gram429 : Tree 12 := .split 11 0x817387a1408184909180983084738173807387a17031 1 7 (-26020829667961) box27686_1_gram430 box27686_1_gram431
private theorem box27686_1_gram429_checked : box27686_1_gram429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram423_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram429_run box27686_1_gram429_left_eq box27686_1_gram429_right_eq box27686_1_gram430_checked box27686_1_gram431_checked

def box27686_1_gram423 : Tree 12 := .split 0 0x0 3 7 (94865629216979) box27686_1_gram424 box27686_1_gram429
private theorem box27686_1_gram423_checked : box27686_1_gram423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram417_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram423_run box27686_1_gram423_left_eq box27686_1_gram423_right_eq box27686_1_gram424_checked box27686_1_gram429_checked

def box27686_1_gram417 : Tree 12 := .split 0 0x0 1 10 (37896595626460) box27686_1_gram418 box27686_1_gram423
private theorem box27686_1_gram417_checked : box27686_1_gram417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram415_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram417_run box27686_1_gram417_left_eq box27686_1_gram417_right_eq box27686_1_gram418_checked box27686_1_gram423_checked

def box27686_1_gram415 : Tree 12 := .split 2 0x84934371 1 7 (-37896595626460) box27686_1_gram416 box27686_1_gram417
private theorem box27686_1_gram415_checked : box27686_1_gram415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram401_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram415_run box27686_1_gram415_left_eq box27686_1_gram415_right_eq box27686_1_gram416_checked box27686_1_gram417_checked

def box27686_1_gram401 : Tree 12 := .split 0 0x0 3 7 (82722108124927) box27686_1_gram402 box27686_1_gram415
theorem box27686_1_gram401_checked : box27686_1_gram401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram400_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram401_run box27686_1_gram401_left_eq box27686_1_gram401_right_eq box27686_1_gram402_checked box27686_1_gram415_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
