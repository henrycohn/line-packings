module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27690Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27690Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27690 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27690_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27690Pattern row27690Cuts (207482242207841, 208221114021707)))).map Grid.toRows)
private def box27690_3_start : Option (Grid 12) := box27690_3_startRows.map Grid.ofRows
private theorem box27690_3_start_eq : (some (angleStart row27690Pattern row27690Cuts (207482242207841, 208221114021707))) = box27690_3_start := by decide +kernel

private def box27690_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_3_start.bind (run row27690Orientation.signs 8 0x76b2635173a996b77586b276618576b2))).map Grid.toRows)
private def box27690_3_gram0_run0 : Option (Grid 12) := box27690_3_gram0_run0Rows.map Grid.ofRows
private theorem box27690_3_gram0_run0_eq : (box27690_3_start.bind (run row27690Orientation.signs 8 0x76b2635173a996b77586b276618576b2)) = box27690_3_gram0_run0 := by decide +kernel

private theorem box27690_3_gram0_run : box27690_3_start.bind (run row27690Orientation.signs 8 0x76b2635173a996b77586b276618576b2) = box27690_3_gram0_run0 :=
  box27690_3_gram0_run0_eq

private def box27690_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27690Orientation.signs box27690_3_gram0_run0 0 0 3 11 (-132924283485875) false).map Grid.toRows)
private def box27690_3_gram0_left : Option (Grid 12) := box27690_3_gram0_leftRows.map Grid.ofRows
private theorem box27690_3_gram0_left_eq : splitChild? row27690Orientation.signs box27690_3_gram0_run0 0 0 3 11 (-132924283485875) false = box27690_3_gram0_left := by decide +kernel

private def box27690_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27690Orientation.signs box27690_3_gram0_run0 0 0 3 11 (-132924283485875) true).map Grid.toRows)
private def box27690_3_gram0_right : Option (Grid 12) := box27690_3_gram0_rightRows.map Grid.ofRows
private theorem box27690_3_gram0_right_eq : splitChild? row27690Orientation.signs box27690_3_gram0_run0 0 0 3 11 (-132924283485875) true = box27690_3_gram0_right := by decide +kernel

private def box27690_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_3_gram0_left.bind (run row27690Orientation.signs 2 0x75a373b8))).map Grid.toRows)
private def box27690_3_gram1_run0 : Option (Grid 12) := box27690_3_gram1_run0Rows.map Grid.ofRows
private theorem box27690_3_gram1_run0_eq : (box27690_3_gram0_left.bind (run row27690Orientation.signs 2 0x75a373b8)) = box27690_3_gram1_run0 := by decide +kernel

private theorem box27690_3_gram1_run : box27690_3_gram0_left.bind (run row27690Orientation.signs 2 0x75a373b8) = box27690_3_gram1_run0 :=
  box27690_3_gram1_run0_eq

private def box27690_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27690Orientation.signs box27690_3_gram1_run0 0 0 3 11 (-170572698753791) false).map Grid.toRows)
private def box27690_3_gram1_left : Option (Grid 12) := box27690_3_gram1_leftRows.map Grid.ofRows
private theorem box27690_3_gram1_left_eq : splitChild? row27690Orientation.signs box27690_3_gram1_run0 0 0 3 11 (-170572698753791) false = box27690_3_gram1_left := by decide +kernel

private def box27690_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27690Orientation.signs box27690_3_gram1_run0 0 0 3 11 (-170572698753791) true).map Grid.toRows)
private def box27690_3_gram1_right : Option (Grid 12) := box27690_3_gram1_rightRows.map Grid.ofRows
private theorem box27690_3_gram1_right_eq : splitChild? row27690Orientation.signs box27690_3_gram1_run0 0 0 3 11 (-170572698753791) true = box27690_3_gram1_right := by decide +kernel

private def box27690_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_3_gram1_left.bind (run row27690Orientation.signs 32 0xb74343b973b8b39797b4b49343a7b39797b4b49043b9a3b873b8a4b7b39797b4b083b0738073a4534031b49073b843b7b3977094b083b073807354815431403143b973b843b7b39797b4b49097a3b083b0738073a3b873b8))).map Grid.toRows)
private def box27690_3_gram2_run0 : Option (Grid 12) := box27690_3_gram2_run0Rows.map Grid.ofRows
private theorem box27690_3_gram2_run0_eq : (box27690_3_gram1_left.bind (run row27690Orientation.signs 32 0xb74343b973b8b39797b4b49343a7b39797b4b49043b9a3b873b8a4b7b39797b4b083b0738073a4534031b49073b843b7b3977094b083b073807354815431403143b973b843b7b39797b4b49097a3b083b0738073a3b873b8)) = box27690_3_gram2_run0 := by decide +kernel

private def box27690_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_3_gram2_run0.bind (run row27690Orientation.signs 12 0xb74343b973b8b39797b4b49343a7b39797b4b49043b9a3b8))).map Grid.toRows)
private def box27690_3_gram2_run32 : Option (Grid 12) := box27690_3_gram2_run32Rows.map Grid.ofRows
private theorem box27690_3_gram2_run32_eq : (box27690_3_gram2_run0.bind (run row27690Orientation.signs 12 0xb74343b973b8b39797b4b49343a7b39797b4b49043b9a3b8)) = box27690_3_gram2_run32 := by decide +kernel

private theorem box27690_3_gram2_run : box27690_3_gram1_left.bind (run row27690Orientation.signs 44 0xb74343b973b8b39797b4b49343a7b39797b4b49043b9a3b873b8a4b7b39797b4b083b0738073a4534031b49073b843b7b3977094b083b073807354815431403143b973b843b7b39797b4b49097a3b083b0738073a3b873b8) = box27690_3_gram2_run32 :=
  run_from_eq row27690Orientation.signs 32 12 0xb74343b973b8b39797b4b49343a7b39797b4b49043b9a3b873b8a4b7b39797b4b083b0738073a4534031b49073b843b7b3977094b083b073807354815431403143b973b843b7b39797b4b49097a3b083b0738073a3b873b8 box27690_3_gram2_run0_eq (box27690_3_gram2_run32_eq)

def box27690_3_gram2 : Tree 12 := .close 44 0xb74343b973b8b39797b4b49343a7b39797b4b49043b9a3b873b8a4b7b39797b4b083b0738073a4534031b49073b843b7b3977094b083b073807354815431403143b973b843b7b39797b4b49097a3b083b0738073a3b873b8
private theorem box27690_3_gram2_checked : box27690_3_gram2.checkToFrom row27690Orientation.signs (fun _ => false) box27690_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box27690_3_gram2_run (by decide +kernel)

private def box27690_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_3_gram1_right.bind (run row27690Orientation.signs 32 0x753273513251523153212130532032b75287b27675a376b271623251503153212130321076ba85baa6b732b7528752b6b576b27676b22130321076ba85baa6b782b732b7b576b2765073a65376b27062213076ba63b9a6b732b7b27696a376a375a3a673a65376b282ba63b9a2b75386b276638596a376a3a673a65385ba63b996856385b5a395a39583603185ba63b9a3b873b895b698b3b573))).map Grid.toRows)
private def box27690_3_gram3_run0 : Option (Grid 12) := box27690_3_gram3_run0Rows.map Grid.ofRows
private theorem box27690_3_gram3_run0_eq : (box27690_3_gram1_right.bind (run row27690Orientation.signs 32 0x753273513251523153212130532032b75287b27675a376b271623251503153212130321076ba85baa6b732b7528752b6b576b27676b22130321076ba85baa6b782b732b7b576b2765073a65376b27062213076ba63b9a6b732b7b27696a376a375a3a673a65376b282ba63b9a2b75386b276638596a376a3a673a65385ba63b996856385b5a395a39583603185ba63b9a3b873b895b698b3b573)) = box27690_3_gram3_run0 := by decide +kernel

private def box27690_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_3_gram3_run0.bind (run row27690Orientation.signs 32 0x753273513251523153212130532032b75287b27675a376b271623251503153212130321076ba85baa6b732b7528752b6b576b27676b22130321076ba85baa6b782b732b7b576b2765073a65376b27062213076ba63b9a6b732b7))).map Grid.toRows)
private def box27690_3_gram3_run32 : Option (Grid 12) := box27690_3_gram3_run32Rows.map Grid.ofRows
private theorem box27690_3_gram3_run32_eq : (box27690_3_gram3_run0.bind (run row27690Orientation.signs 32 0x753273513251523153212130532032b75287b27675a376b271623251503153212130321076ba85baa6b732b7528752b6b576b27676b22130321076ba85baa6b782b732b7b576b2765073a65376b27062213076ba63b9a6b732b7)) = box27690_3_gram3_run32 := by decide +kernel

private def box27690_3_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_3_gram3_run32.bind (run row27690Orientation.signs 13 0x753273513251523153212130532032b75287b27675a376b27162))).map Grid.toRows)
private def box27690_3_gram3_run64 : Option (Grid 12) := box27690_3_gram3_run64Rows.map Grid.ofRows
private theorem box27690_3_gram3_run64_eq : (box27690_3_gram3_run32.bind (run row27690Orientation.signs 13 0x753273513251523153212130532032b75287b27675a376b27162)) = box27690_3_gram3_run64 := by decide +kernel

private theorem box27690_3_gram3_run : box27690_3_gram1_right.bind (run row27690Orientation.signs 77 0x753273513251523153212130532032b75287b27675a376b271623251503153212130321076ba85baa6b732b7528752b6b576b27676b22130321076ba85baa6b782b732b7b576b2765073a65376b27062213076ba63b9a6b732b7b27696a376a375a3a673a65376b282ba63b9a2b75386b276638596a376a3a673a65385ba63b996856385b5a395a39583603185ba63b9a3b873b895b698b3b573) = box27690_3_gram3_run64 :=
  run_from_eq row27690Orientation.signs 32 45 0x753273513251523153212130532032b75287b27675a376b271623251503153212130321076ba85baa6b732b7528752b6b576b27676b22130321076ba85baa6b782b732b7b576b2765073a65376b27062213076ba63b9a6b732b7b27696a376a375a3a673a65376b282ba63b9a2b75386b276638596a376a3a673a65385ba63b996856385b5a395a39583603185ba63b9a3b873b895b698b3b573 box27690_3_gram3_run0_eq (run_from_eq row27690Orientation.signs 32 13 0x753273513251523153212130532032b75287b27675a376b271623251503153212130321076ba85baa6b732b7528752b6b576b27676b22130321076ba85baa6b782b732b7b576b2765073a65376b27062213076ba63b9a6b732b7 box27690_3_gram3_run32_eq (box27690_3_gram3_run64_eq))

def box27690_3_gram3 : Tree 12 := .close 77 0x753273513251523153212130532032b75287b27675a376b271623251503153212130321076ba85baa6b732b7528752b6b576b27676b22130321076ba85baa6b782b732b7b576b2765073a65376b27062213076ba63b9a6b732b7b27696a376a375a3a673a65376b282ba63b9a2b75386b276638596a376a3a673a65385ba63b996856385b5a395a39583603185ba63b9a3b873b895b698b3b573
private theorem box27690_3_gram3_checked : box27690_3_gram3.checkToFrom row27690Orientation.signs (fun _ => false) box27690_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box27690_3_gram3_run (by decide +kernel)

def box27690_3_gram1 : Tree 12 := .split 2 0x75a373b8 3 11 (-170572698753791) box27690_3_gram2 box27690_3_gram3
private theorem box27690_3_gram1_checked : box27690_3_gram1.checkToFrom row27690Orientation.signs (fun _ => false) box27690_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27690_3_gram1_run box27690_3_gram1_left_eq box27690_3_gram1_right_eq box27690_3_gram2_checked box27690_3_gram3_checked

private def box27690_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_3_gram0_right.bind (run row27690Orientation.signs 26 0x312032b7b387b2767385765376b285ba75ba53baa3b863b7b387b2767385b5a375a3b57375ba63b9a3b873b8b397b57373b973b8))).map Grid.toRows)
private def box27690_3_gram4_run0 : Option (Grid 12) := box27690_3_gram4_run0Rows.map Grid.ofRows
private theorem box27690_3_gram4_run0_eq : (box27690_3_gram0_right.bind (run row27690Orientation.signs 26 0x312032b7b387b2767385765376b285ba75ba53baa3b863b7b387b2767385b5a375a3b57375ba63b9a3b873b8b397b57373b973b8)) = box27690_3_gram4_run0 := by decide +kernel

private theorem box27690_3_gram4_run : box27690_3_gram0_right.bind (run row27690Orientation.signs 26 0x312032b7b387b2767385765376b285ba75ba53baa3b863b7b387b2767385b5a375a3b57375ba63b9a3b873b8b397b57373b973b8) = box27690_3_gram4_run0 :=
  box27690_3_gram4_run0_eq

def box27690_3_gram4 : Tree 12 := .close 26 0x312032b7b387b2767385765376b285ba75ba53baa3b863b7b387b2767385b5a375a3b57375ba63b9a3b873b8b397b57373b973b8
private theorem box27690_3_gram4_checked : box27690_3_gram4.checkToFrom row27690Orientation.signs (fun _ => false) box27690_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box27690_3_gram4_run (by decide +kernel)

def box27690_3_gram0 : Tree 12 := .split 8 0x76b2635173a996b77586b276618576b2 3 11 (-132924283485875) box27690_3_gram1 box27690_3_gram4
private theorem box27690_3_gram0_checked : box27690_3_gram0.checkToFrom row27690Orientation.signs (fun _ => false) box27690_3_start = true :=
  Tree.checkToFrom_split_eq box27690_3_gram0_run box27690_3_gram0_left_eq box27690_3_gram0_right_eq box27690_3_gram1_checked box27690_3_gram4_checked

def box27690_3 : CoherenceTree 12 := .box box27690_3_gram0

theorem box27690_3_checked : box27690_3.withAngles row27690Pattern row27690Orientation.signs row27690Cuts
    (fun _ _ => false) (207482242207841, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27690Pattern) (s := row27690Orientation.signs) (cuts := row27690Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 208221114021707)) (t := box27690_3_gram0)
    box27690_3_start_eq box27690_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
