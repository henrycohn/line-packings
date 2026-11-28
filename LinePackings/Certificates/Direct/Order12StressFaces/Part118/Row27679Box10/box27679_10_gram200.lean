module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.Bounds

/-! # Gram checks for row 27679 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_10_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram168_right.bind (run row27679Orientation.signs 3 0x7031b7417341))).map Grid.toRows)
private def box27679_10_gram200_run0 : Option (Grid 12) := box27679_10_gram200_run0Rows.map Grid.ofRows
private theorem box27679_10_gram200_run0_eq : (box27679_10_gram168_right.bind (run row27679Orientation.signs 3 0x7031b7417341)) = box27679_10_gram200_run0 := by decide +kernel

private theorem box27679_10_gram200_run : box27679_10_gram168_right.bind (run row27679Orientation.signs 3 0x7031b7417341) = box27679_10_gram200_run0 :=
  box27679_10_gram200_run0_eq

private def box27679_10_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram200_run0 0 0 3 4 (156392964869026) false).map Grid.toRows)
private def box27679_10_gram200_left : Option (Grid 12) := box27679_10_gram200_leftRows.map Grid.ofRows
private theorem box27679_10_gram200_left_eq : splitChild? row27679Orientation.signs box27679_10_gram200_run0 0 0 3 4 (156392964869026) false = box27679_10_gram200_left := by decide +kernel

private def box27679_10_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram200_run0 0 0 3 4 (156392964869026) true).map Grid.toRows)
private def box27679_10_gram200_right : Option (Grid 12) := box27679_10_gram200_rightRows.map Grid.ofRows
private theorem box27679_10_gram200_right_eq : splitChild? row27679Orientation.signs box27679_10_gram200_run0 0 0 3 4 (156392964869026) true = box27679_10_gram200_right := by decide +kernel

private def box27679_10_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram200_left.bind (run row27679Orientation.signs 3 0x765391434031))).map Grid.toRows)
private def box27679_10_gram201_run0 : Option (Grid 12) := box27679_10_gram201_run0Rows.map Grid.ofRows
private theorem box27679_10_gram201_run0_eq : (box27679_10_gram200_left.bind (run row27679Orientation.signs 3 0x765391434031)) = box27679_10_gram201_run0 := by decide +kernel

private theorem box27679_10_gram201_run : box27679_10_gram200_left.bind (run row27679Orientation.signs 3 0x765391434031) = box27679_10_gram201_run0 :=
  box27679_10_gram201_run0_eq

private def box27679_10_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram201_run0 0 0 1 7 (-70799353198145) false).map Grid.toRows)
private def box27679_10_gram201_left : Option (Grid 12) := box27679_10_gram201_leftRows.map Grid.ofRows
private theorem box27679_10_gram201_left_eq : splitChild? row27679Orientation.signs box27679_10_gram201_run0 0 0 1 7 (-70799353198145) false = box27679_10_gram201_left := by decide +kernel

private def box27679_10_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram201_run0 0 0 1 7 (-70799353198145) true).map Grid.toRows)
private def box27679_10_gram201_right : Option (Grid 12) := box27679_10_gram201_rightRows.map Grid.ofRows
private theorem box27679_10_gram201_right_eq : splitChild? row27679Orientation.signs box27679_10_gram201_run0 0 0 1 7 (-70799353198145) true = box27679_10_gram201_right := by decide +kernel

private def box27679_10_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram201_left.bind (run row27679Orientation.signs 7 0x867276323270a897987197417041))).map Grid.toRows)
private def box27679_10_gram202_run0 : Option (Grid 12) := box27679_10_gram202_run0Rows.map Grid.ofRows
private theorem box27679_10_gram202_run0_eq : (box27679_10_gram201_left.bind (run row27679Orientation.signs 7 0x867276323270a897987197417041)) = box27679_10_gram202_run0 := by decide +kernel

private theorem box27679_10_gram202_run : box27679_10_gram201_left.bind (run row27679Orientation.signs 7 0x867276323270a897987197417041) = box27679_10_gram202_run0 :=
  box27679_10_gram202_run0_eq

private def box27679_10_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram202_run0 0 0 3 4 (151479796653951) false).map Grid.toRows)
private def box27679_10_gram202_left : Option (Grid 12) := box27679_10_gram202_leftRows.map Grid.ofRows
private theorem box27679_10_gram202_left_eq : splitChild? row27679Orientation.signs box27679_10_gram202_run0 0 0 3 4 (151479796653951) false = box27679_10_gram202_left := by decide +kernel

private def box27679_10_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram202_run0 0 0 3 4 (151479796653951) true).map Grid.toRows)
private def box27679_10_gram202_right : Option (Grid 12) := box27679_10_gram202_rightRows.map Grid.ofRows
private theorem box27679_10_gram202_right_eq : splitChild? row27679Orientation.signs box27679_10_gram202_run0 0 0 3 4 (151479796653951) true = box27679_10_gram202_right := by decide +kernel

private def box27679_10_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram202_left.bind (run row27679Orientation.signs 32 0xa17575a35341a387a8715471a1877596a895a17575a3a9739571857185baa3877596a89575a3a973b57195718571534185baa3877596a89575a3b571957185715471534185baa3877596a89575a3a973b57195718571547185baa3877596a89575a3a973b57195718571534185baa3877596a89575a3a973b571957185715471534185ba75a3b5715471a3879270a897a39775a37632b781987197413270a397a387b184b19381938173984391439043734170414031))).map Grid.toRows)
private def box27679_10_gram203_run0 : Option (Grid 12) := box27679_10_gram203_run0Rows.map Grid.ofRows
private theorem box27679_10_gram203_run0_eq : (box27679_10_gram202_left.bind (run row27679Orientation.signs 32 0xa17575a35341a387a8715471a1877596a895a17575a3a9739571857185baa3877596a89575a3a973b57195718571534185baa3877596a89575a3b571957185715471534185baa3877596a89575a3a973b57195718571547185baa3877596a89575a3a973b57195718571534185baa3877596a89575a3a973b571957185715471534185ba75a3b5715471a3879270a897a39775a37632b781987197413270a397a387b184b19381938173984391439043734170414031)) = box27679_10_gram203_run0 := by decide +kernel

private def box27679_10_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram203_run0.bind (run row27679Orientation.signs 32 0xa17575a35341a387a8715471a1877596a895a17575a3a9739571857185baa3877596a89575a3a973b57195718571534185baa3877596a89575a3b571957185715471534185baa3877596a89575a3a973b57195718571547185baa3877596a89575a3a973b57195718571534185baa3877596a89575a3))).map Grid.toRows)
private def box27679_10_gram203_run32 : Option (Grid 12) := box27679_10_gram203_run32Rows.map Grid.ofRows
private theorem box27679_10_gram203_run32_eq : (box27679_10_gram203_run0.bind (run row27679Orientation.signs 32 0xa17575a35341a387a8715471a1877596a895a17575a3a9739571857185baa3877596a89575a3a973b57195718571534185baa3877596a89575a3b571957185715471534185baa3877596a89575a3a973b57195718571547185baa3877596a89575a3a973b57195718571534185baa3877596a89575a3)) = box27679_10_gram203_run32 := by decide +kernel

private def box27679_10_gram203_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram203_run32.bind (run row27679Orientation.signs 27 0xa17575a35341a387a8715471a1877596a895a17575a3a9739571857185baa3877596a89575a3a973b57195718571534185baa3877596))).map Grid.toRows)
private def box27679_10_gram203_run64 : Option (Grid 12) := box27679_10_gram203_run64Rows.map Grid.ofRows
private theorem box27679_10_gram203_run64_eq : (box27679_10_gram203_run32.bind (run row27679Orientation.signs 27 0xa17575a35341a387a8715471a1877596a895a17575a3a9739571857185baa3877596a89575a3a973b57195718571534185baa3877596)) = box27679_10_gram203_run64 := by decide +kernel

private theorem box27679_10_gram203_run : box27679_10_gram202_left.bind (run row27679Orientation.signs 91 0xa17575a35341a387a8715471a1877596a895a17575a3a9739571857185baa3877596a89575a3a973b57195718571534185baa3877596a89575a3b571957185715471534185baa3877596a89575a3a973b57195718571547185baa3877596a89575a3a973b57195718571534185baa3877596a89575a3a973b571957185715471534185ba75a3b5715471a3879270a897a39775a37632b781987197413270a397a387b184b19381938173984391439043734170414031) = box27679_10_gram203_run64 :=
  run_from_eq row27679Orientation.signs 32 59 0xa17575a35341a387a8715471a1877596a895a17575a3a9739571857185baa3877596a89575a3a973b57195718571534185baa3877596a89575a3b571957185715471534185baa3877596a89575a3a973b57195718571547185baa3877596a89575a3a973b57195718571534185baa3877596a89575a3a973b571957185715471534185ba75a3b5715471a3879270a897a39775a37632b781987197413270a397a387b184b19381938173984391439043734170414031 box27679_10_gram203_run0_eq (run_from_eq row27679Orientation.signs 32 27 0xa17575a35341a387a8715471a1877596a895a17575a3a9739571857185baa3877596a89575a3a973b57195718571534185baa3877596a89575a3b571957185715471534185baa3877596a89575a3a973b57195718571547185baa3877596a89575a3a973b57195718571534185baa3877596a89575a3 box27679_10_gram203_run32_eq (box27679_10_gram203_run64_eq))

private def box27679_10_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram203_run64 0 0 1 7 (-75438716631535) false).map Grid.toRows)
private def box27679_10_gram203_left : Option (Grid 12) := box27679_10_gram203_leftRows.map Grid.ofRows
private theorem box27679_10_gram203_left_eq : splitChild? row27679Orientation.signs box27679_10_gram203_run64 0 0 1 7 (-75438716631535) false = box27679_10_gram203_left := by decide +kernel

private def box27679_10_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram203_run64 0 0 1 7 (-75438716631535) true).map Grid.toRows)
private def box27679_10_gram203_right : Option (Grid 12) := box27679_10_gram203_rightRows.map Grid.ofRows
private theorem box27679_10_gram203_right_eq : splitChild? row27679Orientation.signs box27679_10_gram203_run64 0 0 1 7 (-75438716631535) true = box27679_10_gram203_right := by decide +kernel

private def box27679_10_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram203_left.bind (run row27679Orientation.signs 23 0x976575a3a35276329571537175415431327053a7a397a3877596529675a3a273527376329571a371974173417041))).map Grid.toRows)
private def box27679_10_gram204_run0 : Option (Grid 12) := box27679_10_gram204_run0Rows.map Grid.ofRows
private theorem box27679_10_gram204_run0_eq : (box27679_10_gram203_left.bind (run row27679Orientation.signs 23 0x976575a3a35276329571537175415431327053a7a397a3877596529675a3a273527376329571a371974173417041)) = box27679_10_gram204_run0 := by decide +kernel

private theorem box27679_10_gram204_run : box27679_10_gram203_left.bind (run row27679Orientation.signs 23 0x976575a3a35276329571537175415431327053a7a397a3877596529675a3a273527376329571a371974173417041) = box27679_10_gram204_run0 :=
  box27679_10_gram204_run0_eq

def box27679_10_gram204 : Tree 12 := .close 23 0x976575a3a35276329571537175415431327053a7a397a3877596529675a3a273527376329571a371974173417041
private theorem box27679_10_gram204_checked : box27679_10_gram204.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram203_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram204_run (by decide +kernel)

private def box27679_10_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram203_right.bind (run row27679Orientation.signs 25 0x917676a561a5a675a175976576a375a3a673a65376325371327053a7a397a387a187759675a3817376329571974173417041))).map Grid.toRows)
private def box27679_10_gram205_run0 : Option (Grid 12) := box27679_10_gram205_run0Rows.map Grid.ofRows
private theorem box27679_10_gram205_run0_eq : (box27679_10_gram203_right.bind (run row27679Orientation.signs 25 0x917676a561a5a675a175976576a375a3a673a65376325371327053a7a397a387a187759675a3817376329571974173417041)) = box27679_10_gram205_run0 := by decide +kernel

private theorem box27679_10_gram205_run : box27679_10_gram203_right.bind (run row27679Orientation.signs 25 0x917676a561a5a675a175976576a375a3a673a65376325371327053a7a397a387a187759675a3817376329571974173417041) = box27679_10_gram205_run0 :=
  box27679_10_gram205_run0_eq

def box27679_10_gram205 : Tree 12 := .close 25 0x917676a561a5a675a175976576a375a3a673a65376325371327053a7a397a387a187759675a3817376329571974173417041
private theorem box27679_10_gram205_checked : box27679_10_gram205.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram203_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram205_run (by decide +kernel)

def box27679_10_gram203 : Tree 12 := .split 91 0xa17575a35341a387a8715471a1877596a895a17575a3a9739571857185baa3877596a89575a3a973b57195718571534185baa3877596a89575a3b571957185715471534185baa3877596a89575a3a973b57195718571547185baa3877596a89575a3a973b57195718571534185baa3877596a89575a3a973b571957185715471534185ba75a3b5715471a3879270a897a39775a37632b781987197413270a397a387b184b19381938173984391439043734170414031 1 7 (-75438716631535) box27679_10_gram204 box27679_10_gram205
private theorem box27679_10_gram203_checked : box27679_10_gram203.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram202_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram203_run box27679_10_gram203_left_eq box27679_10_gram203_right_eq box27679_10_gram204_checked box27679_10_gram205_checked

private def box27679_10_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram202_right.bind (run row27679Orientation.signs 32 0x1063607263917651619061a5609475a3a673607276916471a3715341643161a5a165a6735471a371a387a1877596a16575a3a673a8719571a371a861a387a18761a5a16575a3a673a8638671a37186b961a5a165a673a653b671a371a387a18761a5a165a673a173a132b781a897a3976197b18476329871847197413270a387b19381932173984391439043734170414031))).map Grid.toRows)
private def box27679_10_gram206_run0 : Option (Grid 12) := box27679_10_gram206_run0Rows.map Grid.ofRows
private theorem box27679_10_gram206_run0_eq : (box27679_10_gram202_right.bind (run row27679Orientation.signs 32 0x1063607263917651619061a5609475a3a673607276916471a3715341643161a5a165a6735471a371a387a1877596a16575a3a673a8719571a371a861a387a18761a5a16575a3a673a8638671a37186b961a5a165a673a653b671a371a387a18761a5a165a673a173a132b781a897a3976197b18476329871847197413270a387b19381932173984391439043734170414031)) = box27679_10_gram206_run0 := by decide +kernel

private def box27679_10_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram206_run0.bind (run row27679Orientation.signs 32 0x1063607263917651619061a5609475a3a673607276916471a3715341643161a5a165a6735471a371a387a1877596a16575a3a673a8719571a371a861a387a18761a5a16575a3a673a8638671a37186b961a5))).map Grid.toRows)
private def box27679_10_gram206_run32 : Option (Grid 12) := box27679_10_gram206_run32Rows.map Grid.ofRows
private theorem box27679_10_gram206_run32_eq : (box27679_10_gram206_run0.bind (run row27679Orientation.signs 32 0x1063607263917651619061a5609475a3a673607276916471a3715341643161a5a165a6735471a371a387a1877596a16575a3a673a8719571a371a861a387a18761a5a16575a3a673a8638671a37186b961a5)) = box27679_10_gram206_run32 := by decide +kernel

private def box27679_10_gram206_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram206_run32.bind (run row27679Orientation.signs 9 0x1063607263917651619061a5609475a3a673))).map Grid.toRows)
private def box27679_10_gram206_run64 : Option (Grid 12) := box27679_10_gram206_run64Rows.map Grid.ofRows
private theorem box27679_10_gram206_run64_eq : (box27679_10_gram206_run32.bind (run row27679Orientation.signs 9 0x1063607263917651619061a5609475a3a673)) = box27679_10_gram206_run64 := by decide +kernel

private theorem box27679_10_gram206_run : box27679_10_gram202_right.bind (run row27679Orientation.signs 73 0x1063607263917651619061a5609475a3a673607276916471a3715341643161a5a165a6735471a371a387a1877596a16575a3a673a8719571a371a861a387a18761a5a16575a3a673a8638671a37186b961a5a165a673a653b671a371a387a18761a5a165a673a173a132b781a897a3976197b18476329871847197413270a387b19381932173984391439043734170414031) = box27679_10_gram206_run64 :=
  run_from_eq row27679Orientation.signs 32 41 0x1063607263917651619061a5609475a3a673607276916471a3715341643161a5a165a6735471a371a387a1877596a16575a3a673a8719571a371a861a387a18761a5a16575a3a673a8638671a37186b961a5a165a673a653b671a371a387a18761a5a165a673a173a132b781a897a3976197b18476329871847197413270a387b19381932173984391439043734170414031 box27679_10_gram206_run0_eq (run_from_eq row27679Orientation.signs 32 9 0x1063607263917651619061a5609475a3a673607276916471a3715341643161a5a165a6735471a371a387a1877596a16575a3a673a8719571a371a861a387a18761a5a16575a3a673a8638671a37186b961a5 box27679_10_gram206_run32_eq (box27679_10_gram206_run64_eq))

def box27679_10_gram206 : Tree 12 := .close 73 0x1063607263917651619061a5609475a3a673607276916471a3715341643161a5a165a6735471a371a387a1877596a16575a3a673a8719571a371a861a387a18761a5a16575a3a673a8638671a37186b961a5a165a673a653b671a371a387a18761a5a165a673a173a132b781a897a3976197b18476329871847197413270a387b19381932173984391439043734170414031
private theorem box27679_10_gram206_checked : box27679_10_gram206.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram202_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram206_run (by decide +kernel)

def box27679_10_gram202 : Tree 12 := .split 7 0x867276323270a897987197417041 3 4 (151479796653951) box27679_10_gram203 box27679_10_gram206
private theorem box27679_10_gram202_checked : box27679_10_gram202.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram201_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram202_run box27679_10_gram202_left_eq box27679_10_gram202_right_eq box27679_10_gram203_checked box27679_10_gram206_checked

private def box27679_10_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram201_right.bind (run row27679Orientation.signs 8 0xa3875341a8b7a397b781547197417341))).map Grid.toRows)
private def box27679_10_gram207_run0 : Option (Grid 12) := box27679_10_gram207_run0Rows.map Grid.ofRows
private theorem box27679_10_gram207_run0_eq : (box27679_10_gram201_right.bind (run row27679Orientation.signs 8 0xa3875341a8b7a397b781547197417341)) = box27679_10_gram207_run0 := by decide +kernel

private theorem box27679_10_gram207_run : box27679_10_gram201_right.bind (run row27679Orientation.signs 8 0xa3875341a8b7a397b781547197417341) = box27679_10_gram207_run0 :=
  box27679_10_gram207_run0_eq

private def box27679_10_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram207_run0 0 0 3 4 (151479796653951) false).map Grid.toRows)
private def box27679_10_gram207_left : Option (Grid 12) := box27679_10_gram207_leftRows.map Grid.ofRows
private theorem box27679_10_gram207_left_eq : splitChild? row27679Orientation.signs box27679_10_gram207_run0 0 0 3 4 (151479796653951) false = box27679_10_gram207_left := by decide +kernel

private def box27679_10_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram207_run0 0 0 3 4 (151479796653951) true).map Grid.toRows)
private def box27679_10_gram207_right : Option (Grid 12) := box27679_10_gram207_rightRows.map Grid.ofRows
private theorem box27679_10_gram207_right_eq : splitChild? row27679Orientation.signs box27679_10_gram207_run0 0 0 3 4 (151479796653951) true = box27679_10_gram207_right := by decide +kernel

private def box27679_10_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram207_left.bind (run row27679Orientation.signs 32 0x5471a387a18775a37563a8715341a387a187a895a165a973a67395718571547185baa897a397619775a376329871b57197413270a397a38775a3b193819398439143734170414031))).map Grid.toRows)
private def box27679_10_gram208_run0 : Option (Grid 12) := box27679_10_gram208_run0Rows.map Grid.ofRows
private theorem box27679_10_gram208_run0_eq : (box27679_10_gram207_left.bind (run row27679Orientation.signs 32 0x5471a387a18775a37563a8715341a387a187a895a165a973a67395718571547185baa897a397619775a376329871b57197413270a397a38775a3b193819398439143734170414031)) = box27679_10_gram208_run0 := by decide +kernel

private def box27679_10_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram208_run0.bind (run row27679Orientation.signs 4 0x5471a387a18775a3))).map Grid.toRows)
private def box27679_10_gram208_run32 : Option (Grid 12) := box27679_10_gram208_run32Rows.map Grid.ofRows
private theorem box27679_10_gram208_run32_eq : (box27679_10_gram208_run0.bind (run row27679Orientation.signs 4 0x5471a387a18775a3)) = box27679_10_gram208_run32 := by decide +kernel

private theorem box27679_10_gram208_run : box27679_10_gram207_left.bind (run row27679Orientation.signs 36 0x5471a387a18775a37563a8715341a387a187a895a165a973a67395718571547185baa897a397619775a376329871b57197413270a397a38775a3b193819398439143734170414031) = box27679_10_gram208_run32 :=
  run_from_eq row27679Orientation.signs 32 4 0x5471a387a18775a37563a8715341a387a187a895a165a973a67395718571547185baa897a397619775a376329871b57197413270a397a38775a3b193819398439143734170414031 box27679_10_gram208_run0_eq (box27679_10_gram208_run32_eq)

private def box27679_10_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram208_run32 0 0 1 7 (-66159989764756) false).map Grid.toRows)
private def box27679_10_gram208_left : Option (Grid 12) := box27679_10_gram208_leftRows.map Grid.ofRows
private theorem box27679_10_gram208_left_eq : splitChild? row27679Orientation.signs box27679_10_gram208_run32 0 0 1 7 (-66159989764756) false = box27679_10_gram208_left := by decide +kernel

private def box27679_10_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram208_run32 0 0 1 7 (-66159989764756) true).map Grid.toRows)
private def box27679_10_gram208_right : Option (Grid 12) := box27679_10_gram208_rightRows.map Grid.ofRows
private theorem box27679_10_gram208_right_eq : splitChild? row27679Orientation.signs box27679_10_gram208_run32 0 0 1 7 (-66159989764756) true = box27679_10_gram208_right := by decide +kernel

private def box27679_10_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram208_left.bind (run row27679Orientation.signs 25 0x976575a3756376329571a3716371537153413270a3877596957661a5a16575a3a673763295715471a3719741734153417041))).map Grid.toRows)
private def box27679_10_gram209_run0 : Option (Grid 12) := box27679_10_gram209_run0Rows.map Grid.ofRows
private theorem box27679_10_gram209_run0_eq : (box27679_10_gram208_left.bind (run row27679Orientation.signs 25 0x976575a3756376329571a3716371537153413270a3877596957661a5a16575a3a673763295715471a3719741734153417041)) = box27679_10_gram209_run0 := by decide +kernel

private theorem box27679_10_gram209_run : box27679_10_gram208_left.bind (run row27679Orientation.signs 25 0x976575a3756376329571a3716371537153413270a3877596957661a5a16575a3a673763295715471a3719741734153417041) = box27679_10_gram209_run0 :=
  box27679_10_gram209_run0_eq

def box27679_10_gram209 : Tree 12 := .close 25 0x976575a3756376329571a3716371537153413270a3877596957661a5a16575a3a673763295715471a3719741734153417041
private theorem box27679_10_gram209_checked : box27679_10_gram209.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram208_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram209_run (by decide +kernel)

private def box27679_10_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram208_right.bind (run row27679Orientation.signs 22 0x976575a3756376329571a37153713270a38775969576a16575a3a67361737632957153719741734153417041))).map Grid.toRows)
private def box27679_10_gram210_run0 : Option (Grid 12) := box27679_10_gram210_run0Rows.map Grid.ofRows
private theorem box27679_10_gram210_run0_eq : (box27679_10_gram208_right.bind (run row27679Orientation.signs 22 0x976575a3756376329571a37153713270a38775969576a16575a3a67361737632957153719741734153417041)) = box27679_10_gram210_run0 := by decide +kernel

private theorem box27679_10_gram210_run : box27679_10_gram208_right.bind (run row27679Orientation.signs 22 0x976575a3756376329571a37153713270a38775969576a16575a3a67361737632957153719741734153417041) = box27679_10_gram210_run0 :=
  box27679_10_gram210_run0_eq

def box27679_10_gram210 : Tree 12 := .close 22 0x976575a3756376329571a37153713270a38775969576a16575a3a67361737632957153719741734153417041
private theorem box27679_10_gram210_checked : box27679_10_gram210.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram208_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram210_run (by decide +kernel)

def box27679_10_gram208 : Tree 12 := .split 36 0x5471a387a18775a37563a8715341a387a187a895a165a973a67395718571547185baa897a397619775a376329871b57197413270a397a38775a3b193819398439143734170414031 1 7 (-66159989764756) box27679_10_gram209 box27679_10_gram210
private theorem box27679_10_gram208_checked : box27679_10_gram208.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram207_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram208_run box27679_10_gram208_left_eq box27679_10_gram208_right_eq box27679_10_gram209_checked box27679_10_gram210_checked

private def box27679_10_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram207_right.bind (run row27679Orientation.signs 32 0x9761762061a560946493a6737653607263715341643161a5a36575a3a67376535471a387a187a36575a3a6737563a8715341a387a187a895a365a165a67395718571547185baa897a397619775a3a97375637632b571974198313270a38775a3b19381939843914390437341534170414031))).map Grid.toRows)
private def box27679_10_gram211_run0 : Option (Grid 12) := box27679_10_gram211_run0Rows.map Grid.ofRows
private theorem box27679_10_gram211_run0_eq : (box27679_10_gram207_right.bind (run row27679Orientation.signs 32 0x9761762061a560946493a6737653607263715341643161a5a36575a3a67376535471a387a187a36575a3a6737563a8715341a387a187a895a365a165a67395718571547185baa897a397619775a3a97375637632b571974198313270a38775a3b19381939843914390437341534170414031)) = box27679_10_gram211_run0 := by decide +kernel

private def box27679_10_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram211_run0.bind (run row27679Orientation.signs 25 0x9761762061a560946493a6737653607263715341643161a5a36575a3a67376535471a387a187a36575a3a6737563a8715341))).map Grid.toRows)
private def box27679_10_gram211_run32 : Option (Grid 12) := box27679_10_gram211_run32Rows.map Grid.ofRows
private theorem box27679_10_gram211_run32_eq : (box27679_10_gram211_run0.bind (run row27679Orientation.signs 25 0x9761762061a560946493a6737653607263715341643161a5a36575a3a67376535471a387a187a36575a3a6737563a8715341)) = box27679_10_gram211_run32 := by decide +kernel

private theorem box27679_10_gram211_run : box27679_10_gram207_right.bind (run row27679Orientation.signs 57 0x9761762061a560946493a6737653607263715341643161a5a36575a3a67376535471a387a187a36575a3a6737563a8715341a387a187a895a365a165a67395718571547185baa897a397619775a3a97375637632b571974198313270a38775a3b19381939843914390437341534170414031) = box27679_10_gram211_run32 :=
  run_from_eq row27679Orientation.signs 32 25 0x9761762061a560946493a6737653607263715341643161a5a36575a3a67376535471a387a187a36575a3a6737563a8715341a387a187a895a365a165a67395718571547185baa897a397619775a3a97375637632b571974198313270a38775a3b19381939843914390437341534170414031 box27679_10_gram211_run0_eq (box27679_10_gram211_run32_eq)

def box27679_10_gram211 : Tree 12 := .close 57 0x9761762061a560946493a6737653607263715341643161a5a36575a3a67376535471a387a187a36575a3a6737563a8715341a387a187a895a365a165a67395718571547185baa897a397619775a3a97375637632b571974198313270a38775a3b19381939843914390437341534170414031
private theorem box27679_10_gram211_checked : box27679_10_gram211.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram207_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram211_run (by decide +kernel)

def box27679_10_gram207 : Tree 12 := .split 8 0xa3875341a8b7a397b781547197417341 3 4 (151479796653951) box27679_10_gram208 box27679_10_gram211
private theorem box27679_10_gram207_checked : box27679_10_gram207.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram201_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram207_run box27679_10_gram207_left_eq box27679_10_gram207_right_eq box27679_10_gram208_checked box27679_10_gram211_checked

def box27679_10_gram201 : Tree 12 := .split 3 0x765391434031 1 7 (-70799353198145) box27679_10_gram202 box27679_10_gram207
private theorem box27679_10_gram201_checked : box27679_10_gram201.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram200_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram201_run box27679_10_gram201_left_eq box27679_10_gram201_right_eq box27679_10_gram202_checked box27679_10_gram207_checked

private def box27679_10_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram200_right.bind (run row27679Orientation.signs 6 0xb184b1938193984391434031))).map Grid.toRows)
private def box27679_10_gram212_run0 : Option (Grid 12) := box27679_10_gram212_run0Rows.map Grid.ofRows
private theorem box27679_10_gram212_run0_eq : (box27679_10_gram200_right.bind (run row27679Orientation.signs 6 0xb184b1938193984391434031)) = box27679_10_gram212_run0 := by decide +kernel

private theorem box27679_10_gram212_run : box27679_10_gram200_right.bind (run row27679Orientation.signs 6 0xb184b1938193984391434031) = box27679_10_gram212_run0 :=
  box27679_10_gram212_run0_eq

private def box27679_10_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram212_run0 0 0 1 7 (-70799353198145) false).map Grid.toRows)
private def box27679_10_gram212_left : Option (Grid 12) := box27679_10_gram212_leftRows.map Grid.ofRows
private theorem box27679_10_gram212_left_eq : splitChild? row27679Orientation.signs box27679_10_gram212_run0 0 0 1 7 (-70799353198145) false = box27679_10_gram212_left := by decide +kernel

private def box27679_10_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram212_run0 0 0 1 7 (-70799353198145) true).map Grid.toRows)
private def box27679_10_gram212_right : Option (Grid 12) := box27679_10_gram212_rightRows.map Grid.ofRows
private theorem box27679_10_gram212_right_eq : splitChild? row27679Orientation.signs box27679_10_gram212_run0 0 0 1 7 (-70799353198145) true = box27679_10_gram212_right := by decide +kernel

private theorem box27679_10_gram213_run : box27679_10_gram212_left.bind (run row27679Orientation.signs 0 0x0) = box27679_10_gram212_left :=
  run_from_zero row27679Orientation.signs 0 box27679_10_gram212_left

private def box27679_10_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram212_left 0 0 3 4 (161306133084101) false).map Grid.toRows)
private def box27679_10_gram213_left : Option (Grid 12) := box27679_10_gram213_leftRows.map Grid.ofRows
private theorem box27679_10_gram213_left_eq : splitChild? row27679Orientation.signs box27679_10_gram212_left 0 0 3 4 (161306133084101) false = box27679_10_gram213_left := by decide +kernel

private def box27679_10_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram212_left 0 0 3 4 (161306133084101) true).map Grid.toRows)
private def box27679_10_gram213_right : Option (Grid 12) := box27679_10_gram213_rightRows.map Grid.ofRows
private theorem box27679_10_gram213_right_eq : splitChild? row27679Orientation.signs box27679_10_gram212_left 0 0 3 4 (161306133084101) true = box27679_10_gram213_right := by decide +kernel

private def box27679_10_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram213_left.bind (run row27679Orientation.signs 32 0x10636072769161a5a673a3b8a187a871a165a673a371a165a673a371a165a673a371a387a187a165a673a1b8a897a397619760737632974198313270a387b184819398439143734170414031))).map Grid.toRows)
private def box27679_10_gram214_run0 : Option (Grid 12) := box27679_10_gram214_run0Rows.map Grid.ofRows
private theorem box27679_10_gram214_run0_eq : (box27679_10_gram213_left.bind (run row27679Orientation.signs 32 0x10636072769161a5a673a3b8a187a871a165a673a371a165a673a371a165a673a371a387a187a165a673a1b8a897a397619760737632974198313270a387b184819398439143734170414031)) = box27679_10_gram214_run0 := by decide +kernel

private def box27679_10_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram214_run0.bind (run row27679Orientation.signs 6 0x10636072769161a5a673a3b8))).map Grid.toRows)
private def box27679_10_gram214_run32 : Option (Grid 12) := box27679_10_gram214_run32Rows.map Grid.ofRows
private theorem box27679_10_gram214_run32_eq : (box27679_10_gram214_run0.bind (run row27679Orientation.signs 6 0x10636072769161a5a673a3b8)) = box27679_10_gram214_run32 := by decide +kernel

private theorem box27679_10_gram214_run : box27679_10_gram213_left.bind (run row27679Orientation.signs 38 0x10636072769161a5a673a3b8a187a871a165a673a371a165a673a371a165a673a371a387a187a165a673a1b8a897a397619760737632974198313270a387b184819398439143734170414031) = box27679_10_gram214_run32 :=
  run_from_eq row27679Orientation.signs 32 6 0x10636072769161a5a673a3b8a187a871a165a673a371a165a673a371a165a673a371a387a187a165a673a1b8a897a397619760737632974198313270a387b184819398439143734170414031 box27679_10_gram214_run0_eq (box27679_10_gram214_run32_eq)

def box27679_10_gram214 : Tree 12 := .close 38 0x10636072769161a5a673a3b8a187a871a165a673a371a165a673a371a165a673a371a387a187a165a673a1b8a897a397619760737632974198313270a387b184819398439143734170414031
private theorem box27679_10_gram214_checked : box27679_10_gram214.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram213_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram214_run (by decide +kernel)

private def box27679_10_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram213_right.bind (run row27679Orientation.signs 30 0x70627691609161a5a673a371a3b8a187a165a673a871a371a187a165a673a897a397619760737632974198313270a387819391439043734170414031))).map Grid.toRows)
private def box27679_10_gram215_run0 : Option (Grid 12) := box27679_10_gram215_run0Rows.map Grid.ofRows
private theorem box27679_10_gram215_run0_eq : (box27679_10_gram213_right.bind (run row27679Orientation.signs 30 0x70627691609161a5a673a371a3b8a187a165a673a871a371a187a165a673a897a397619760737632974198313270a387819391439043734170414031)) = box27679_10_gram215_run0 := by decide +kernel

private theorem box27679_10_gram215_run : box27679_10_gram213_right.bind (run row27679Orientation.signs 30 0x70627691609161a5a673a371a3b8a187a165a673a871a371a187a165a673a897a397619760737632974198313270a387819391439043734170414031) = box27679_10_gram215_run0 :=
  box27679_10_gram215_run0_eq

def box27679_10_gram215 : Tree 12 := .close 30 0x70627691609161a5a673a371a3b8a187a165a673a871a371a187a165a673a897a397619760737632974198313270a387819391439043734170414031
private theorem box27679_10_gram215_checked : box27679_10_gram215.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram213_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram215_run (by decide +kernel)

def box27679_10_gram213 : Tree 12 := .split 0 0x0 3 4 (161306133084101) box27679_10_gram214 box27679_10_gram215
private theorem box27679_10_gram213_checked : box27679_10_gram213.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram212_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram213_run box27679_10_gram213_left_eq box27679_10_gram213_right_eq box27679_10_gram214_checked box27679_10_gram215_checked

private def box27679_10_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram212_right.bind (run row27679Orientation.signs 32 0xa17575a37563a4715471a3415341a17575a375635471a3415341a17575a37563a47154715341a17575a375635471a3415341a17575a375635471a341534175a3a4715471a341a17575a3a3417632a4713270a18753417031a8b7a397b7815471974173417041))).map Grid.toRows)
private def box27679_10_gram216_run0 : Option (Grid 12) := box27679_10_gram216_run0Rows.map Grid.ofRows
private theorem box27679_10_gram216_run0_eq : (box27679_10_gram212_right.bind (run row27679Orientation.signs 32 0xa17575a37563a4715471a3415341a17575a375635471a3415341a17575a37563a47154715341a17575a375635471a3415341a17575a375635471a341534175a3a4715471a341a17575a3a3417632a4713270a18753417031a8b7a397b7815471974173417041)) = box27679_10_gram216_run0 := by decide +kernel

private def box27679_10_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram216_run0.bind (run row27679Orientation.signs 19 0xa17575a37563a4715471a3415341a17575a375635471a3415341a17575a37563a47154715341))).map Grid.toRows)
private def box27679_10_gram216_run32 : Option (Grid 12) := box27679_10_gram216_run32Rows.map Grid.ofRows
private theorem box27679_10_gram216_run32_eq : (box27679_10_gram216_run0.bind (run row27679Orientation.signs 19 0xa17575a37563a4715471a3415341a17575a375635471a3415341a17575a37563a47154715341)) = box27679_10_gram216_run32 := by decide +kernel

private theorem box27679_10_gram216_run : box27679_10_gram212_right.bind (run row27679Orientation.signs 51 0xa17575a37563a4715471a3415341a17575a375635471a3415341a17575a37563a47154715341a17575a375635471a3415341a17575a375635471a341534175a3a4715471a341a17575a3a3417632a4713270a18753417031a8b7a397b7815471974173417041) = box27679_10_gram216_run32 :=
  run_from_eq row27679Orientation.signs 32 19 0xa17575a37563a4715471a3415341a17575a375635471a3415341a17575a37563a47154715341a17575a375635471a3415341a17575a375635471a341534175a3a4715471a341a17575a3a3417632a4713270a18753417031a8b7a397b7815471974173417041 box27679_10_gram216_run0_eq (box27679_10_gram216_run32_eq)

private def box27679_10_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram216_run32 0 0 3 4 (161306133084101) false).map Grid.toRows)
private def box27679_10_gram216_left : Option (Grid 12) := box27679_10_gram216_leftRows.map Grid.ofRows
private theorem box27679_10_gram216_left_eq : splitChild? row27679Orientation.signs box27679_10_gram216_run32 0 0 3 4 (161306133084101) false = box27679_10_gram216_left := by decide +kernel

private def box27679_10_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram216_run32 0 0 3 4 (161306133084101) true).map Grid.toRows)
private def box27679_10_gram216_right : Option (Grid 12) := box27679_10_gram216_rightRows.map Grid.ofRows
private theorem box27679_10_gram216_right_eq : splitChild? row27679Orientation.signs box27679_10_gram216_run32 0 0 3 4 (161306133084101) true = box27679_10_gram216_right := by decide +kernel

private def box27679_10_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram216_left.bind (run row27679Orientation.signs 32 0x976197416197719661a5a673765375a1a37163715341a3b861a5a17575a3a6737563a8715471a3415341a187a365a16575a3a6737563a871a4715471a3415341a897a365a16575a3a67361737563763254719741534198313270a39775a381937563984391435471a3417341534170414031))).map Grid.toRows)
private def box27679_10_gram217_run0 : Option (Grid 12) := box27679_10_gram217_run0Rows.map Grid.ofRows
private theorem box27679_10_gram217_run0_eq : (box27679_10_gram216_left.bind (run row27679Orientation.signs 32 0x976197416197719661a5a673765375a1a37163715341a3b861a5a17575a3a6737563a8715471a3415341a187a365a16575a3a6737563a871a4715471a3415341a897a365a16575a3a67361737563763254719741534198313270a39775a381937563984391435471a3417341534170414031)) = box27679_10_gram217_run0 := by decide +kernel

private def box27679_10_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram217_run0.bind (run row27679Orientation.signs 25 0x976197416197719661a5a673765375a1a37163715341a3b861a5a17575a3a6737563a8715471a3415341a187a365a16575a3))).map Grid.toRows)
private def box27679_10_gram217_run32 : Option (Grid 12) := box27679_10_gram217_run32Rows.map Grid.ofRows
private theorem box27679_10_gram217_run32_eq : (box27679_10_gram217_run0.bind (run row27679Orientation.signs 25 0x976197416197719661a5a673765375a1a37163715341a3b861a5a17575a3a6737563a8715471a3415341a187a365a16575a3)) = box27679_10_gram217_run32 := by decide +kernel

private theorem box27679_10_gram217_run : box27679_10_gram216_left.bind (run row27679Orientation.signs 57 0x976197416197719661a5a673765375a1a37163715341a3b861a5a17575a3a6737563a8715471a3415341a187a365a16575a3a6737563a871a4715471a3415341a897a365a16575a3a67361737563763254719741534198313270a39775a381937563984391435471a3417341534170414031) = box27679_10_gram217_run32 :=
  run_from_eq row27679Orientation.signs 32 25 0x976197416197719661a5a673765375a1a37163715341a3b861a5a17575a3a6737563a8715471a3415341a187a365a16575a3a6737563a871a4715471a3415341a897a365a16575a3a67361737563763254719741534198313270a39775a381937563984391435471a3417341534170414031 box27679_10_gram217_run0_eq (box27679_10_gram217_run32_eq)

def box27679_10_gram217 : Tree 12 := .close 57 0x976197416197719661a5a673765375a1a37163715341a3b861a5a17575a3a6737563a8715471a3415341a187a365a16575a3a6737563a871a4715471a3415341a897a365a16575a3a67361737563763254719741534198313270a39775a381937563984391435471a3417341534170414031
private theorem box27679_10_gram217_checked : box27679_10_gram217.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram216_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram217_run (by decide +kernel)

private def box27679_10_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram216_right.bind (run row27679Orientation.signs 32 0x719661a5a67361737632a371a3413270a187a895a165a67361737632a97195718571a471a3719741a34198317031327085baa16575a38193a6736173756398439143b571a471a3417341534170414031))).map Grid.toRows)
private def box27679_10_gram218_run0 : Option (Grid 12) := box27679_10_gram218_run0Rows.map Grid.ofRows
private theorem box27679_10_gram218_run0_eq : (box27679_10_gram216_right.bind (run row27679Orientation.signs 32 0x719661a5a67361737632a371a3413270a187a895a165a67361737632a97195718571a471a3719741a34198317031327085baa16575a38193a6736173756398439143b571a471a3417341534170414031)) = box27679_10_gram218_run0 := by decide +kernel

private def box27679_10_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram218_run0.bind (run row27679Orientation.signs 8 0x719661a5a67361737632a371a3413270))).map Grid.toRows)
private def box27679_10_gram218_run32 : Option (Grid 12) := box27679_10_gram218_run32Rows.map Grid.ofRows
private theorem box27679_10_gram218_run32_eq : (box27679_10_gram218_run0.bind (run row27679Orientation.signs 8 0x719661a5a67361737632a371a3413270)) = box27679_10_gram218_run32 := by decide +kernel

private theorem box27679_10_gram218_run : box27679_10_gram216_right.bind (run row27679Orientation.signs 40 0x719661a5a67361737632a371a3413270a187a895a165a67361737632a97195718571a471a3719741a34198317031327085baa16575a38193a6736173756398439143b571a471a3417341534170414031) = box27679_10_gram218_run32 :=
  run_from_eq row27679Orientation.signs 32 8 0x719661a5a67361737632a371a3413270a187a895a165a67361737632a97195718571a471a3719741a34198317031327085baa16575a38193a6736173756398439143b571a471a3417341534170414031 box27679_10_gram218_run0_eq (box27679_10_gram218_run32_eq)

def box27679_10_gram218 : Tree 12 := .close 40 0x719661a5a67361737632a371a3413270a187a895a165a67361737632a97195718571a471a3719741a34198317031327085baa16575a38193a6736173756398439143b571a471a3417341534170414031
private theorem box27679_10_gram218_checked : box27679_10_gram218.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram216_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram218_run (by decide +kernel)

def box27679_10_gram216 : Tree 12 := .split 51 0xa17575a37563a4715471a3415341a17575a375635471a3415341a17575a37563a47154715341a17575a375635471a3415341a17575a375635471a341534175a3a4715471a341a17575a3a3417632a4713270a18753417031a8b7a397b7815471974173417041 3 4 (161306133084101) box27679_10_gram217 box27679_10_gram218
private theorem box27679_10_gram216_checked : box27679_10_gram216.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram212_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram216_run box27679_10_gram216_left_eq box27679_10_gram216_right_eq box27679_10_gram217_checked box27679_10_gram218_checked

def box27679_10_gram212 : Tree 12 := .split 6 0xb184b1938193984391434031 1 7 (-70799353198145) box27679_10_gram213 box27679_10_gram216
private theorem box27679_10_gram212_checked : box27679_10_gram212.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram200_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram212_run box27679_10_gram212_left_eq box27679_10_gram212_right_eq box27679_10_gram213_checked box27679_10_gram216_checked

def box27679_10_gram200 : Tree 12 := .split 3 0x7031b7417341 3 4 (156392964869026) box27679_10_gram201 box27679_10_gram212
theorem box27679_10_gram200_checked : box27679_10_gram200.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram168_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram200_run box27679_10_gram200_left_eq box27679_10_gram200_right_eq box27679_10_gram201_checked box27679_10_gram212_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
