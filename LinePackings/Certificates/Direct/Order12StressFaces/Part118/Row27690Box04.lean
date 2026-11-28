module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27690Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27690Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27690 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27690_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27690Pattern row27690Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27690_4_start : Option (Grid 12) := box27690_4_startRows.map Grid.ofRows
private theorem box27690_4_start_eq : (some (angleStart row27690Pattern row27690Cuts (208221114021707, 208590549928640))) = box27690_4_start := by decide +kernel

private def box27690_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_4_start.bind (run row27690Orientation.signs 11 0x76b2b27676b2635173a996b7b3977586b27676856185))).map Grid.toRows)
private def box27690_4_gram0_run0 : Option (Grid 12) := box27690_4_gram0_run0Rows.map Grid.ofRows
private theorem box27690_4_gram0_run0_eq : (box27690_4_start.bind (run row27690Orientation.signs 11 0x76b2b27676b2635173a996b7b3977586b27676856185)) = box27690_4_gram0_run0 := by decide +kernel

private theorem box27690_4_gram0_run : box27690_4_start.bind (run row27690Orientation.signs 11 0x76b2b27676b2635173a996b7b3977586b27676856185) = box27690_4_gram0_run0 :=
  box27690_4_gram0_run0_eq

private def box27690_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27690Orientation.signs box27690_4_gram0_run0 0 0 3 11 (-136097342981045) false).map Grid.toRows)
private def box27690_4_gram0_left : Option (Grid 12) := box27690_4_gram0_leftRows.map Grid.ofRows
private theorem box27690_4_gram0_left_eq : splitChild? row27690Orientation.signs box27690_4_gram0_run0 0 0 3 11 (-136097342981045) false = box27690_4_gram0_left := by decide +kernel

private def box27690_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27690Orientation.signs box27690_4_gram0_run0 0 0 3 11 (-136097342981045) true).map Grid.toRows)
private def box27690_4_gram0_right : Option (Grid 12) := box27690_4_gram0_rightRows.map Grid.ofRows
private theorem box27690_4_gram0_right_eq : splitChild? row27690Orientation.signs box27690_4_gram0_run0 0 0 3 11 (-136097342981045) true = box27690_4_gram0_right := by decide +kernel

private def box27690_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_4_gram0_left.bind (run row27690Orientation.signs 2 0x75a373b8))).map Grid.toRows)
private def box27690_4_gram1_run0 : Option (Grid 12) := box27690_4_gram1_run0Rows.map Grid.ofRows
private theorem box27690_4_gram1_run0_eq : (box27690_4_gram0_left.bind (run row27690Orientation.signs 2 0x75a373b8)) = box27690_4_gram1_run0 := by decide +kernel

private theorem box27690_4_gram1_run : box27690_4_gram0_left.bind (run row27690Orientation.signs 2 0x75a373b8) = box27690_4_gram1_run0 :=
  box27690_4_gram1_run0_eq

private def box27690_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27690Orientation.signs box27690_4_gram1_run0 0 0 3 11 (-172343946454843) false).map Grid.toRows)
private def box27690_4_gram1_left : Option (Grid 12) := box27690_4_gram1_leftRows.map Grid.ofRows
private theorem box27690_4_gram1_left_eq : splitChild? row27690Orientation.signs box27690_4_gram1_run0 0 0 3 11 (-172343946454843) false = box27690_4_gram1_left := by decide +kernel

private def box27690_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27690Orientation.signs box27690_4_gram1_run0 0 0 3 11 (-172343946454843) true).map Grid.toRows)
private def box27690_4_gram1_right : Option (Grid 12) := box27690_4_gram1_rightRows.map Grid.ofRows
private theorem box27690_4_gram1_right_eq : splitChild? row27690Orientation.signs box27690_4_gram1_run0 0 0 3 11 (-172343946454843) true = box27690_4_gram1_right := by decide +kernel

private def box27690_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_4_gram1_left.bind (run row27690Orientation.signs 32 0x974343b997b873b898b743a7b39797b498b397a3b49343b9a3b873b8a4b743a7b39797b498a3b490a3b8a4b7403143b9a4b884b743b7b39797b4b49097a3b083b0738073a3b873b8))).map Grid.toRows)
private def box27690_4_gram2_run0 : Option (Grid 12) := box27690_4_gram2_run0Rows.map Grid.ofRows
private theorem box27690_4_gram2_run0_eq : (box27690_4_gram1_left.bind (run row27690Orientation.signs 32 0x974343b997b873b898b743a7b39797b498b397a3b49343b9a3b873b8a4b743a7b39797b498a3b490a3b8a4b7403143b9a4b884b743b7b39797b4b49097a3b083b0738073a3b873b8)) = box27690_4_gram2_run0 := by decide +kernel

private def box27690_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_4_gram2_run0.bind (run row27690Orientation.signs 4 0x974343b997b873b8))).map Grid.toRows)
private def box27690_4_gram2_run32 : Option (Grid 12) := box27690_4_gram2_run32Rows.map Grid.ofRows
private theorem box27690_4_gram2_run32_eq : (box27690_4_gram2_run0.bind (run row27690Orientation.signs 4 0x974343b997b873b8)) = box27690_4_gram2_run32 := by decide +kernel

private theorem box27690_4_gram2_run : box27690_4_gram1_left.bind (run row27690Orientation.signs 36 0x974343b997b873b898b743a7b39797b498b397a3b49343b9a3b873b8a4b743a7b39797b498a3b490a3b8a4b7403143b9a4b884b743b7b39797b4b49097a3b083b0738073a3b873b8) = box27690_4_gram2_run32 :=
  run_from_eq row27690Orientation.signs 32 4 0x974343b997b873b898b743a7b39797b498b397a3b49343b9a3b873b8a4b743a7b39797b498a3b490a3b8a4b7403143b9a4b884b743b7b39797b4b49097a3b083b0738073a3b873b8 box27690_4_gram2_run0_eq (box27690_4_gram2_run32_eq)

def box27690_4_gram2 : Tree 12 := .close 36 0x974343b997b873b898b743a7b39797b498b397a3b49343b9a3b873b8a4b743a7b39797b498a3b490a3b8a4b7403143b9a4b884b743b7b39797b4b49097a3b083b0738073a3b873b8
private theorem box27690_4_gram2_checked : box27690_4_gram2.checkToFrom row27690Orientation.signs (fun _ => false) box27690_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box27690_4_gram2_run (by decide +kernel)

private def box27690_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_4_gram1_right.bind (run row27690Orientation.signs 32 0x528775b652b6b57675a3b273b563b372637273627632325153212130321076ba85ba63b9a6b782b732b75287b576b27696a375a3a65376b253212130321076ba85ba63b9a6b782b732b75287b576b27663a596a375a3a65376b22130321076ba63b9a6b782b732b75386b27696a376a3a673a65376b2213082ba63b9a2b732b7b276638596a376a3a673a65385ba63b99685638598a3b5a395a3958385baa3b873b895b698b3b573))).map Grid.toRows)
private def box27690_4_gram3_run0 : Option (Grid 12) := box27690_4_gram3_run0Rows.map Grid.ofRows
private theorem box27690_4_gram3_run0_eq : (box27690_4_gram1_right.bind (run row27690Orientation.signs 32 0x528775b652b6b57675a3b273b563b372637273627632325153212130321076ba85ba63b9a6b782b732b75287b576b27696a375a3a65376b253212130321076ba85ba63b9a6b782b732b75287b576b27663a596a375a3a65376b22130321076ba63b9a6b782b732b75386b27696a376a3a673a65376b2213082ba63b9a2b732b7b276638596a376a3a673a65385ba63b99685638598a3b5a395a3958385baa3b873b895b698b3b573)) = box27690_4_gram3_run0 := by decide +kernel

private def box27690_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_4_gram3_run0.bind (run row27690Orientation.signs 32 0x528775b652b6b57675a3b273b563b372637273627632325153212130321076ba85ba63b9a6b782b732b75287b576b27696a375a3a65376b253212130321076ba85ba63b9a6b782b732b75287b576b27663a596a375a3a65376b22130321076ba63b9a6b782b732b7))).map Grid.toRows)
private def box27690_4_gram3_run32 : Option (Grid 12) := box27690_4_gram3_run32Rows.map Grid.ofRows
private theorem box27690_4_gram3_run32_eq : (box27690_4_gram3_run0.bind (run row27690Orientation.signs 32 0x528775b652b6b57675a3b273b563b372637273627632325153212130321076ba85ba63b9a6b782b732b75287b576b27696a375a3a65376b253212130321076ba85ba63b9a6b782b732b75287b576b27663a596a375a3a65376b22130321076ba63b9a6b782b732b7)) = box27690_4_gram3_run32 := by decide +kernel

private def box27690_4_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_4_gram3_run32.bind (run row27690Orientation.signs 20 0x528775b652b6b57675a3b273b563b372637273627632325153212130321076ba85ba63b9a6b782b7))).map Grid.toRows)
private def box27690_4_gram3_run64 : Option (Grid 12) := box27690_4_gram3_run64Rows.map Grid.ofRows
private theorem box27690_4_gram3_run64_eq : (box27690_4_gram3_run32.bind (run row27690Orientation.signs 20 0x528775b652b6b57675a3b273b563b372637273627632325153212130321076ba85ba63b9a6b782b7)) = box27690_4_gram3_run64 := by decide +kernel

private theorem box27690_4_gram3_run : box27690_4_gram1_right.bind (run row27690Orientation.signs 84 0x528775b652b6b57675a3b273b563b372637273627632325153212130321076ba85ba63b9a6b782b732b75287b576b27696a375a3a65376b253212130321076ba85ba63b9a6b782b732b75287b576b27663a596a375a3a65376b22130321076ba63b9a6b782b732b75386b27696a376a3a673a65376b2213082ba63b9a2b732b7b276638596a376a3a673a65385ba63b99685638598a3b5a395a3958385baa3b873b895b698b3b573) = box27690_4_gram3_run64 :=
  run_from_eq row27690Orientation.signs 32 52 0x528775b652b6b57675a3b273b563b372637273627632325153212130321076ba85ba63b9a6b782b732b75287b576b27696a375a3a65376b253212130321076ba85ba63b9a6b782b732b75287b576b27663a596a375a3a65376b22130321076ba63b9a6b782b732b75386b27696a376a3a673a65376b2213082ba63b9a2b732b7b276638596a376a3a673a65385ba63b99685638598a3b5a395a3958385baa3b873b895b698b3b573 box27690_4_gram3_run0_eq (run_from_eq row27690Orientation.signs 32 20 0x528775b652b6b57675a3b273b563b372637273627632325153212130321076ba85ba63b9a6b782b732b75287b576b27696a375a3a65376b253212130321076ba85ba63b9a6b782b732b75287b576b27663a596a375a3a65376b22130321076ba63b9a6b782b732b7 box27690_4_gram3_run32_eq (box27690_4_gram3_run64_eq))

def box27690_4_gram3 : Tree 12 := .close 84 0x528775b652b6b57675a3b273b563b372637273627632325153212130321076ba85ba63b9a6b782b732b75287b576b27696a375a3a65376b253212130321076ba85ba63b9a6b782b732b75287b576b27663a596a375a3a65376b22130321076ba63b9a6b782b732b75386b27696a376a3a673a65376b2213082ba63b9a2b732b7b276638596a376a3a673a65385ba63b99685638598a3b5a395a3958385baa3b873b895b698b3b573
private theorem box27690_4_gram3_checked : box27690_4_gram3.checkToFrom row27690Orientation.signs (fun _ => false) box27690_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box27690_4_gram3_run (by decide +kernel)

def box27690_4_gram1 : Tree 12 := .split 2 0x75a373b8 3 11 (-172343946454843) box27690_4_gram2 box27690_4_gram3
private theorem box27690_4_gram1_checked : box27690_4_gram1.checkToFrom row27690Orientation.signs (fun _ => false) box27690_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27690_4_gram1_run box27690_4_gram1_left_eq box27690_4_gram1_right_eq box27690_4_gram2_checked box27690_4_gram3_checked

private def box27690_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_4_gram0_right.bind (run row27690Orientation.signs 27 0x7352321075ba53baa3b852b732b752b6b276b37576a3b5a375a3a653213053baa3b863b732b7b387738575a3b57373b963b9a3b873b8))).map Grid.toRows)
private def box27690_4_gram4_run0 : Option (Grid 12) := box27690_4_gram4_run0Rows.map Grid.ofRows
private theorem box27690_4_gram4_run0_eq : (box27690_4_gram0_right.bind (run row27690Orientation.signs 27 0x7352321075ba53baa3b852b732b752b6b276b37576a3b5a375a3a653213053baa3b863b732b7b387738575a3b57373b963b9a3b873b8)) = box27690_4_gram4_run0 := by decide +kernel

private theorem box27690_4_gram4_run : box27690_4_gram0_right.bind (run row27690Orientation.signs 27 0x7352321075ba53baa3b852b732b752b6b276b37576a3b5a375a3a653213053baa3b863b732b7b387738575a3b57373b963b9a3b873b8) = box27690_4_gram4_run0 :=
  box27690_4_gram4_run0_eq

def box27690_4_gram4 : Tree 12 := .close 27 0x7352321075ba53baa3b852b732b752b6b276b37576a3b5a375a3a653213053baa3b863b732b7b387738575a3b57373b963b9a3b873b8
private theorem box27690_4_gram4_checked : box27690_4_gram4.checkToFrom row27690Orientation.signs (fun _ => false) box27690_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box27690_4_gram4_run (by decide +kernel)

def box27690_4_gram0 : Tree 12 := .split 11 0x76b2b27676b2635173a996b7b3977586b27676856185 3 11 (-136097342981045) box27690_4_gram1 box27690_4_gram4
private theorem box27690_4_gram0_checked : box27690_4_gram0.checkToFrom row27690Orientation.signs (fun _ => false) box27690_4_start = true :=
  Tree.checkToFrom_split_eq box27690_4_gram0_run box27690_4_gram0_left_eq box27690_4_gram0_right_eq box27690_4_gram1_checked box27690_4_gram4_checked

def box27690_4 : CoherenceTree 12 := .box box27690_4_gram0

theorem box27690_4_checked : box27690_4.withAngles row27690Pattern row27690Orientation.signs row27690Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27690Pattern) (s := row27690Orientation.signs) (cuts := row27690Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27690_4_gram0)
    box27690_4_start_eq box27690_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
