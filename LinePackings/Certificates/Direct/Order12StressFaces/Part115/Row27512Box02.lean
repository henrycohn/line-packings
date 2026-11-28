module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27512Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27512Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27512 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27512_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27512Pattern row27512Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27512_2_start : Option (Grid 12) := box27512_2_startRows.map Grid.ofRows
private theorem box27512_2_start_eq : (some (angleStart row27512Pattern row27512Cuts (204526754952379, 204896190859312))) = box27512_2_start := by decide +kernel

private def box27512_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_2_start.bind (run row27512Orientation.signs 4 0xb18696b186b19140))).map Grid.toRows)
private def box27512_2_gram0_run0 : Option (Grid 12) := box27512_2_gram0_run0Rows.map Grid.ofRows
private theorem box27512_2_gram0_run0_eq : (box27512_2_start.bind (run row27512Orientation.signs 4 0xb18696b186b19140)) = box27512_2_gram0_run0 := by decide +kernel

private theorem box27512_2_gram0_run : box27512_2_start.bind (run row27512Orientation.signs 4 0xb18696b186b19140) = box27512_2_gram0_run0 :=
  box27512_2_gram0_run0_eq

private def box27512_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_2_gram0_run0 0 0 3 11 (-110324860391599) false).map Grid.toRows)
private def box27512_2_gram0_left : Option (Grid 12) := box27512_2_gram0_leftRows.map Grid.ofRows
private theorem box27512_2_gram0_left_eq : splitChild? row27512Orientation.signs box27512_2_gram0_run0 0 0 3 11 (-110324860391599) false = box27512_2_gram0_left := by decide +kernel

private def box27512_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_2_gram0_run0 0 0 3 11 (-110324860391599) true).map Grid.toRows)
private def box27512_2_gram0_right : Option (Grid 12) := box27512_2_gram0_rightRows.map Grid.ofRows
private theorem box27512_2_gram0_right_eq : splitChild? row27512Orientation.signs box27512_2_gram0_run0 0 0 3 11 (-110324860391599) true = box27512_2_gram0_right := by decide +kernel

private def box27512_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_2_gram0_left.bind (run row27512Orientation.signs 1 0x63b1))).map Grid.toRows)
private def box27512_2_gram1_run0 : Option (Grid 12) := box27512_2_gram1_run0Rows.map Grid.ofRows
private theorem box27512_2_gram1_run0_eq : (box27512_2_gram0_left.bind (run row27512Orientation.signs 1 0x63b1)) = box27512_2_gram1_run0 := by decide +kernel

private theorem box27512_2_gram1_run : box27512_2_gram0_left.bind (run row27512Orientation.signs 1 0x63b1) = box27512_2_gram1_run0 :=
  box27512_2_gram1_run0_eq

private def box27512_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_2_gram1_run0 0 0 3 11 (-157610525625456) false).map Grid.toRows)
private def box27512_2_gram1_left : Option (Grid 12) := box27512_2_gram1_leftRows.map Grid.ofRows
private theorem box27512_2_gram1_left_eq : splitChild? row27512Orientation.signs box27512_2_gram1_run0 0 0 3 11 (-157610525625456) false = box27512_2_gram1_left := by decide +kernel

private def box27512_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_2_gram1_run0 0 0 3 11 (-157610525625456) true).map Grid.toRows)
private def box27512_2_gram1_right : Option (Grid 12) := box27512_2_gram1_rightRows.map Grid.ofRows
private theorem box27512_2_gram1_right_eq : splitChild? row27512Orientation.signs box27512_2_gram1_run0 0 0 3 11 (-157610525625456) true = box27512_2_gram1_right := by decide +kernel

private def box27512_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_2_gram1_left.bind (run row27512Orientation.signs 12 0xb963b341963163b943b9918696b498b391b3b49363b143b1))).map Grid.toRows)
private def box27512_2_gram2_run0 : Option (Grid 12) := box27512_2_gram2_run0Rows.map Grid.ofRows
private theorem box27512_2_gram2_run0_eq : (box27512_2_gram1_left.bind (run row27512Orientation.signs 12 0xb963b341963163b943b9918696b498b391b3b49363b143b1)) = box27512_2_gram2_run0 := by decide +kernel

private theorem box27512_2_gram2_run : box27512_2_gram1_left.bind (run row27512Orientation.signs 12 0xb963b341963163b943b9918696b498b391b3b49363b143b1) = box27512_2_gram2_run0 :=
  box27512_2_gram2_run0_eq

def box27512_2_gram2 : Tree 12 := .close 12 0xb963b341963163b943b9918696b498b391b3b49363b143b1
private theorem box27512_2_gram2_checked : box27512_2_gram2.checkToFrom row27512Orientation.signs (fun _ => false) box27512_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box27512_2_gram2_run (by decide +kernel)

private def box27512_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_2_gram1_right.bind (run row27512Orientation.signs 20 0x43b9b46143616120b1636031612063b9b3616031612063b9b1639631603163b99186968363b998b3))).map Grid.toRows)
private def box27512_2_gram3_run0 : Option (Grid 12) := box27512_2_gram3_run0Rows.map Grid.ofRows
private theorem box27512_2_gram3_run0_eq : (box27512_2_gram1_right.bind (run row27512Orientation.signs 20 0x43b9b46143616120b1636031612063b9b3616031612063b9b1639631603163b99186968363b998b3)) = box27512_2_gram3_run0 := by decide +kernel

private theorem box27512_2_gram3_run : box27512_2_gram1_right.bind (run row27512Orientation.signs 20 0x43b9b46143616120b1636031612063b9b3616031612063b9b1639631603163b99186968363b998b3) = box27512_2_gram3_run0 :=
  box27512_2_gram3_run0_eq

def box27512_2_gram3 : Tree 12 := .close 20 0x43b9b46143616120b1636031612063b9b3616031612063b9b1639631603163b99186968363b998b3
private theorem box27512_2_gram3_checked : box27512_2_gram3.checkToFrom row27512Orientation.signs (fun _ => false) box27512_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box27512_2_gram3_run (by decide +kernel)

def box27512_2_gram1 : Tree 12 := .split 1 0x63b1 3 11 (-157610525625456) box27512_2_gram2 box27512_2_gram3
private theorem box27512_2_gram1_checked : box27512_2_gram1.checkToFrom row27512Orientation.signs (fun _ => false) box27512_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27512_2_gram1_run box27512_2_gram1_left_eq box27512_2_gram1_right_eq box27512_2_gram2_checked box27512_2_gram3_checked

private theorem box27512_2_gram4_run : box27512_2_gram0_right.bind (run row27512Orientation.signs 0 0x0) = box27512_2_gram0_right :=
  run_from_zero row27512Orientation.signs 0 box27512_2_gram0_right

private def box27512_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_2_gram0_right 0 0 3 11 (-63039195157743) false).map Grid.toRows)
private def box27512_2_gram4_left : Option (Grid 12) := box27512_2_gram4_leftRows.map Grid.ofRows
private theorem box27512_2_gram4_left_eq : splitChild? row27512Orientation.signs box27512_2_gram0_right 0 0 3 11 (-63039195157743) false = box27512_2_gram4_left := by decide +kernel

private def box27512_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_2_gram0_right 0 0 3 11 (-63039195157743) true).map Grid.toRows)
private def box27512_2_gram4_right : Option (Grid 12) := box27512_2_gram4_rightRows.map Grid.ofRows
private theorem box27512_2_gram4_right_eq : splitChild? row27512Orientation.signs box27512_2_gram0_right 0 0 3 11 (-63039195157743) true = box27512_2_gram4_right := by decide +kernel

private def box27512_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_2_gram4_left.bind (run row27512Orientation.signs 2 0xb06163b9))).map Grid.toRows)
private def box27512_2_gram5_run0 : Option (Grid 12) := box27512_2_gram5_run0Rows.map Grid.ofRows
private theorem box27512_2_gram5_run0_eq : (box27512_2_gram4_left.bind (run row27512Orientation.signs 2 0xb06163b9)) = box27512_2_gram5_run0 := by decide +kernel

private theorem box27512_2_gram5_run : box27512_2_gram4_left.bind (run row27512Orientation.signs 2 0xb06163b9) = box27512_2_gram5_run0 :=
  box27512_2_gram5_run0_eq

private def box27512_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_2_gram5_run0 0 0 1 11 (59725375051509) false).map Grid.toRows)
private def box27512_2_gram5_left : Option (Grid 12) := box27512_2_gram5_leftRows.map Grid.ofRows
private theorem box27512_2_gram5_left_eq : splitChild? row27512Orientation.signs box27512_2_gram5_run0 0 0 1 11 (59725375051509) false = box27512_2_gram5_left := by decide +kernel

private def box27512_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_2_gram5_run0 0 0 1 11 (59725375051509) true).map Grid.toRows)
private def box27512_2_gram5_right : Option (Grid 12) := box27512_2_gram5_rightRows.map Grid.ofRows
private theorem box27512_2_gram5_right_eq : splitChild? row27512Orientation.signs box27512_2_gram5_run0 0 0 1 11 (59725375051509) true = box27512_2_gram5_right := by decide +kernel

private def box27512_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_2_gram5_left.bind (run row27512Orientation.signs 5 0x216063b9965365b163b1))).map Grid.toRows)
private def box27512_2_gram6_run0 : Option (Grid 12) := box27512_2_gram6_run0Rows.map Grid.ofRows
private theorem box27512_2_gram6_run0_eq : (box27512_2_gram5_left.bind (run row27512Orientation.signs 5 0x216063b9965365b163b1)) = box27512_2_gram6_run0 := by decide +kernel

private theorem box27512_2_gram6_run : box27512_2_gram5_left.bind (run row27512Orientation.signs 5 0x216063b9965365b163b1) = box27512_2_gram6_run0 :=
  box27512_2_gram6_run0_eq

private def box27512_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_2_gram6_run0 0 0 3 11 (-86682027774671) false).map Grid.toRows)
private def box27512_2_gram6_left : Option (Grid 12) := box27512_2_gram6_leftRows.map Grid.ofRows
private theorem box27512_2_gram6_left_eq : splitChild? row27512Orientation.signs box27512_2_gram6_run0 0 0 3 11 (-86682027774671) false = box27512_2_gram6_left := by decide +kernel

private def box27512_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_2_gram6_run0 0 0 3 11 (-86682027774671) true).map Grid.toRows)
private def box27512_2_gram6_right : Option (Grid 12) := box27512_2_gram6_rightRows.map Grid.ofRows
private theorem box27512_2_gram6_right_eq : splitChild? row27512Orientation.signs box27512_2_gram6_run0 0 0 3 11 (-86682027774671) true = box27512_2_gram6_right := by decide +kernel

private def box27512_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_2_gram6_left.bind (run row27512Orientation.signs 23 0x32102163326121306120321032b1b26160312160612060316021216061206031602121606120603163b9965363b1))).map Grid.toRows)
private def box27512_2_gram7_run0 : Option (Grid 12) := box27512_2_gram7_run0Rows.map Grid.ofRows
private theorem box27512_2_gram7_run0_eq : (box27512_2_gram6_left.bind (run row27512Orientation.signs 23 0x32102163326121306120321032b1b26160312160612060316021216061206031602121606120603163b9965363b1)) = box27512_2_gram7_run0 := by decide +kernel

private theorem box27512_2_gram7_run : box27512_2_gram6_left.bind (run row27512Orientation.signs 23 0x32102163326121306120321032b1b26160312160612060316021216061206031602121606120603163b9965363b1) = box27512_2_gram7_run0 :=
  box27512_2_gram7_run0_eq

def box27512_2_gram7 : Tree 12 := .close 23 0x32102163326121306120321032b1b26160312160612060316021216061206031602121606120603163b9965363b1
private theorem box27512_2_gram7_checked : box27512_2_gram7.checkToFrom row27512Orientation.signs (fun _ => false) box27512_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box27512_2_gram7_run (by decide +kernel)

private def box27512_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_2_gram6_right.bind (run row27512Orientation.signs 11 0xb26121606021216063b960949683b21091b898b3b031))).map Grid.toRows)
private def box27512_2_gram8_run0 : Option (Grid 12) := box27512_2_gram8_run0Rows.map Grid.ofRows
private theorem box27512_2_gram8_run0_eq : (box27512_2_gram6_right.bind (run row27512Orientation.signs 11 0xb26121606021216063b960949683b21091b898b3b031)) = box27512_2_gram8_run0 := by decide +kernel

private theorem box27512_2_gram8_run : box27512_2_gram6_right.bind (run row27512Orientation.signs 11 0xb26121606021216063b960949683b21091b898b3b031) = box27512_2_gram8_run0 :=
  box27512_2_gram8_run0_eq

private def box27512_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_2_gram8_run0 0 0 1 11 (37739452487697) false).map Grid.toRows)
private def box27512_2_gram8_left : Option (Grid 12) := box27512_2_gram8_leftRows.map Grid.ofRows
private theorem box27512_2_gram8_left_eq : splitChild? row27512Orientation.signs box27512_2_gram8_run0 0 0 1 11 (37739452487697) false = box27512_2_gram8_left := by decide +kernel

private def box27512_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_2_gram8_run0 0 0 1 11 (37739452487697) true).map Grid.toRows)
private def box27512_2_gram8_right : Option (Grid 12) := box27512_2_gram8_rightRows.map Grid.ofRows
private theorem box27512_2_gram8_right_eq : splitChild? row27512Orientation.signs box27512_2_gram8_run0 0 0 1 11 (37739452487697) true = box27512_2_gram8_right := by decide +kernel

private def box27512_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_2_gram8_left.bind (run row27512Orientation.signs 6 0x312032b621b632b1b261b210))).map Grid.toRows)
private def box27512_2_gram9_run0 : Option (Grid 12) := box27512_2_gram9_run0Rows.map Grid.ofRows
private theorem box27512_2_gram9_run0_eq : (box27512_2_gram8_left.bind (run row27512Orientation.signs 6 0x312032b621b632b1b261b210)) = box27512_2_gram9_run0 := by decide +kernel

private theorem box27512_2_gram9_run : box27512_2_gram8_left.bind (run row27512Orientation.signs 6 0x312032b621b632b1b261b210) = box27512_2_gram9_run0 :=
  box27512_2_gram9_run0_eq

def box27512_2_gram9 : Tree 12 := .close 6 0x312032b621b632b1b261b210
private theorem box27512_2_gram9_checked : box27512_2_gram9.checkToFrom row27512Orientation.signs (fun _ => false) box27512_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box27512_2_gram9_run (by decide +kernel)

private def box27512_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_2_gram8_right.bind (run row27512Orientation.signs 12 0xb362b261326163212130b21032b6619491b363b1b0313210))).map Grid.toRows)
private def box27512_2_gram10_run0 : Option (Grid 12) := box27512_2_gram10_run0Rows.map Grid.ofRows
private theorem box27512_2_gram10_run0_eq : (box27512_2_gram8_right.bind (run row27512Orientation.signs 12 0xb362b261326163212130b21032b6619491b363b1b0313210)) = box27512_2_gram10_run0 := by decide +kernel

private theorem box27512_2_gram10_run : box27512_2_gram8_right.bind (run row27512Orientation.signs 12 0xb362b261326163212130b21032b6619491b363b1b0313210) = box27512_2_gram10_run0 :=
  box27512_2_gram10_run0_eq

def box27512_2_gram10 : Tree 12 := .close 12 0xb362b261326163212130b21032b6619491b363b1b0313210
private theorem box27512_2_gram10_checked : box27512_2_gram10.checkToFrom row27512Orientation.signs (fun _ => false) box27512_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box27512_2_gram10_run (by decide +kernel)

def box27512_2_gram8 : Tree 12 := .split 11 0xb26121606021216063b960949683b21091b898b3b031 1 11 (37739452487697) box27512_2_gram9 box27512_2_gram10
private theorem box27512_2_gram8_checked : box27512_2_gram8.checkToFrom row27512Orientation.signs (fun _ => false) box27512_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box27512_2_gram8_run box27512_2_gram8_left_eq box27512_2_gram8_right_eq box27512_2_gram9_checked box27512_2_gram10_checked

def box27512_2_gram6 : Tree 12 := .split 5 0x216063b9965365b163b1 3 11 (-86682027774671) box27512_2_gram7 box27512_2_gram8
private theorem box27512_2_gram6_checked : box27512_2_gram6.checkToFrom row27512Orientation.signs (fun _ => false) box27512_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box27512_2_gram6_run box27512_2_gram6_left_eq box27512_2_gram6_right_eq box27512_2_gram7_checked box27512_2_gram8_checked

private def box27512_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_2_gram5_right.bind (run row27512Orientation.signs 28 0x312032612160612063b9b361603160212160612063b9b3616031602121606120603160212160612063b1603163b9b186965386b165b163b1))).map Grid.toRows)
private def box27512_2_gram11_run0 : Option (Grid 12) := box27512_2_gram11_run0Rows.map Grid.ofRows
private theorem box27512_2_gram11_run0_eq : (box27512_2_gram5_right.bind (run row27512Orientation.signs 28 0x312032612160612063b9b361603160212160612063b9b3616031602121606120603160212160612063b1603163b9b186965386b165b163b1)) = box27512_2_gram11_run0 := by decide +kernel

private theorem box27512_2_gram11_run : box27512_2_gram5_right.bind (run row27512Orientation.signs 28 0x312032612160612063b9b361603160212160612063b9b3616031602121606120603160212160612063b1603163b9b186965386b165b163b1) = box27512_2_gram11_run0 :=
  box27512_2_gram11_run0_eq

def box27512_2_gram11 : Tree 12 := .close 28 0x312032612160612063b9b361603160212160612063b9b3616031602121606120603160212160612063b1603163b9b186965386b165b163b1
private theorem box27512_2_gram11_checked : box27512_2_gram11.checkToFrom row27512Orientation.signs (fun _ => false) box27512_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box27512_2_gram11_run (by decide +kernel)

def box27512_2_gram5 : Tree 12 := .split 2 0xb06163b9 1 11 (59725375051509) box27512_2_gram6 box27512_2_gram11
private theorem box27512_2_gram5_checked : box27512_2_gram5.checkToFrom row27512Orientation.signs (fun _ => false) box27512_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box27512_2_gram5_run box27512_2_gram5_left_eq box27512_2_gram5_right_eq box27512_2_gram6_checked box27512_2_gram11_checked

private def box27512_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_2_gram4_right.bind (run row27512Orientation.signs 32 0x6021216091b8b398609498b3b0939683b16363b16021b1632160b398609498b3968363b160212160b398609498b39683b16363b1b39898b3859363b8b39898b3))).map Grid.toRows)
private def box27512_2_gram12_run0 : Option (Grid 12) := box27512_2_gram12_run0Rows.map Grid.ofRows
private theorem box27512_2_gram12_run0_eq : (box27512_2_gram4_right.bind (run row27512Orientation.signs 32 0x6021216091b8b398609498b3b0939683b16363b16021b1632160b398609498b3968363b160212160b398609498b39683b16363b1b39898b3859363b8b39898b3)) = box27512_2_gram12_run0 := by decide +kernel

private theorem box27512_2_gram12_run : box27512_2_gram4_right.bind (run row27512Orientation.signs 32 0x6021216091b8b398609498b3b0939683b16363b16021b1632160b398609498b3968363b160212160b398609498b39683b16363b1b39898b3859363b8b39898b3) = box27512_2_gram12_run0 :=
  box27512_2_gram12_run0_eq

private def box27512_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_2_gram12_run0 0 0 1 11 (55660602129851) false).map Grid.toRows)
private def box27512_2_gram12_left : Option (Grid 12) := box27512_2_gram12_leftRows.map Grid.ofRows
private theorem box27512_2_gram12_left_eq : splitChild? row27512Orientation.signs box27512_2_gram12_run0 0 0 1 11 (55660602129851) false = box27512_2_gram12_left := by decide +kernel

private def box27512_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_2_gram12_run0 0 0 1 11 (55660602129851) true).map Grid.toRows)
private def box27512_2_gram12_right : Option (Grid 12) := box27512_2_gram12_rightRows.map Grid.ofRows
private theorem box27512_2_gram12_right_eq : splitChild? row27512Orientation.signs box27512_2_gram12_run0 0 0 1 11 (55660602129851) true = box27512_2_gram12_right := by decide +kernel

private def box27512_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_2_gram12_left.bind (run row27512Orientation.signs 19 0x603263b132b1b26160212130b210321032b6619491b3968363b132b1b261b231b03121603210))).map Grid.toRows)
private def box27512_2_gram13_run0 : Option (Grid 12) := box27512_2_gram13_run0Rows.map Grid.ofRows
private theorem box27512_2_gram13_run0_eq : (box27512_2_gram12_left.bind (run row27512Orientation.signs 19 0x603263b132b1b26160212130b210321032b6619491b3968363b132b1b261b231b03121603210)) = box27512_2_gram13_run0 := by decide +kernel

private theorem box27512_2_gram13_run : box27512_2_gram12_left.bind (run row27512Orientation.signs 19 0x603263b132b1b26160212130b210321032b6619491b3968363b132b1b261b231b03121603210) = box27512_2_gram13_run0 :=
  box27512_2_gram13_run0_eq

def box27512_2_gram13 : Tree 12 := .close 19 0x603263b132b1b26160212130b210321032b6619491b3968363b132b1b261b231b03121603210
private theorem box27512_2_gram13_checked : box27512_2_gram13.checkToFrom row27512Orientation.signs (fun _ => false) box27512_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box27512_2_gram13_run (by decide +kernel)

private def box27512_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_2_gram12_right.bind (run row27512Orientation.signs 27 0xa29792b6a29592b3b2635263b2615261326192312130b2103210a9b892b632b6ba85619496b385b365b391b3b163ba5363b1b261b031))).map Grid.toRows)
private def box27512_2_gram14_run0 : Option (Grid 12) := box27512_2_gram14_run0Rows.map Grid.ofRows
private theorem box27512_2_gram14_run0_eq : (box27512_2_gram12_right.bind (run row27512Orientation.signs 27 0xa29792b6a29592b3b2635263b2615261326192312130b2103210a9b892b632b6ba85619496b385b365b391b3b163ba5363b1b261b031)) = box27512_2_gram14_run0 := by decide +kernel

private theorem box27512_2_gram14_run : box27512_2_gram12_right.bind (run row27512Orientation.signs 27 0xa29792b6a29592b3b2635263b2615261326192312130b2103210a9b892b632b6ba85619496b385b365b391b3b163ba5363b1b261b031) = box27512_2_gram14_run0 :=
  box27512_2_gram14_run0_eq

def box27512_2_gram14 : Tree 12 := .close 27 0xa29792b6a29592b3b2635263b2615261326192312130b2103210a9b892b632b6ba85619496b385b365b391b3b163ba5363b1b261b031
private theorem box27512_2_gram14_checked : box27512_2_gram14.checkToFrom row27512Orientation.signs (fun _ => false) box27512_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box27512_2_gram14_run (by decide +kernel)

def box27512_2_gram12 : Tree 12 := .split 32 0x6021216091b8b398609498b3b0939683b16363b16021b1632160b398609498b3968363b160212160b398609498b39683b16363b1b39898b3859363b8b39898b3 1 11 (55660602129851) box27512_2_gram13 box27512_2_gram14
private theorem box27512_2_gram12_checked : box27512_2_gram12.checkToFrom row27512Orientation.signs (fun _ => false) box27512_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box27512_2_gram12_run box27512_2_gram12_left_eq box27512_2_gram12_right_eq box27512_2_gram13_checked box27512_2_gram14_checked

def box27512_2_gram4 : Tree 12 := .split 0 0x0 3 11 (-63039195157743) box27512_2_gram5 box27512_2_gram12
private theorem box27512_2_gram4_checked : box27512_2_gram4.checkToFrom row27512Orientation.signs (fun _ => false) box27512_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27512_2_gram4_run box27512_2_gram4_left_eq box27512_2_gram4_right_eq box27512_2_gram5_checked box27512_2_gram12_checked

def box27512_2_gram0 : Tree 12 := .split 4 0xb18696b186b19140 3 11 (-110324860391599) box27512_2_gram1 box27512_2_gram4
private theorem box27512_2_gram0_checked : box27512_2_gram0.checkToFrom row27512Orientation.signs (fun _ => false) box27512_2_start = true :=
  Tree.checkToFrom_split_eq box27512_2_gram0_run box27512_2_gram0_left_eq box27512_2_gram0_right_eq box27512_2_gram1_checked box27512_2_gram4_checked

def box27512_2 : CoherenceTree 12 := .box box27512_2_gram0

theorem box27512_2_checked : box27512_2.withAngles row27512Pattern row27512Orientation.signs row27512Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27512Pattern) (s := row27512Orientation.signs) (cuts := row27512Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27512_2_gram0)
    box27512_2_start_eq box27512_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
