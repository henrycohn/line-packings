module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27690Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27690Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27690 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27690_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27690Pattern row27690Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27690_7_start : Option (Grid 12) := box27690_7_startRows.map Grid.ofRows
private theorem box27690_7_start_eq : (some (angleStart row27690Pattern row27690Cuts (209329421742506, 209698857649439))) = box27690_7_start := by decide +kernel

private def box27690_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_7_start.bind (run row27690Orientation.signs 8 0x76b273a996b7a4b7b3977586b2765481))).map Grid.toRows)
private def box27690_7_gram0_run0 : Option (Grid 12) := box27690_7_gram0_run0Rows.map Grid.ofRows
private theorem box27690_7_gram0_run0_eq : (box27690_7_start.bind (run row27690Orientation.signs 8 0x76b273a996b7a4b7b3977586b2765481)) = box27690_7_gram0_run0 := by decide +kernel

private theorem box27690_7_gram0_run : box27690_7_start.bind (run row27690Orientation.signs 8 0x76b273a996b7a4b7b3977586b2765481) = box27690_7_gram0_run0 :=
  box27690_7_gram0_run0_eq

private def box27690_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27690Orientation.signs box27690_7_gram0_run0 0 0 3 11 (-141372396302504) false).map Grid.toRows)
private def box27690_7_gram0_left : Option (Grid 12) := box27690_7_gram0_leftRows.map Grid.ofRows
private theorem box27690_7_gram0_left_eq : splitChild? row27690Orientation.signs box27690_7_gram0_run0 0 0 3 11 (-141372396302504) false = box27690_7_gram0_left := by decide +kernel

private def box27690_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27690Orientation.signs box27690_7_gram0_run0 0 0 3 11 (-141372396302504) true).map Grid.toRows)
private def box27690_7_gram0_right : Option (Grid 12) := box27690_7_gram0_rightRows.map Grid.ofRows
private theorem box27690_7_gram0_right_eq : splitChild? row27690Orientation.signs box27690_7_gram0_run0 0 0 3 11 (-141372396302504) true = box27690_7_gram0_right := by decide +kernel

private def box27690_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_7_gram0_left.bind (run row27690Orientation.signs 2 0x75a373b8))).map Grid.toRows)
private def box27690_7_gram1_run0 : Option (Grid 12) := box27690_7_gram1_run0Rows.map Grid.ofRows
private theorem box27690_7_gram1_run0_eq : (box27690_7_gram0_left.bind (run row27690Orientation.signs 2 0x75a373b8)) = box27690_7_gram1_run0 := by decide +kernel

private theorem box27690_7_gram1_run : box27690_7_gram0_left.bind (run row27690Orientation.signs 2 0x75a373b8) = box27690_7_gram1_run0 :=
  box27690_7_gram1_run0_eq

private def box27690_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27690Orientation.signs box27690_7_gram1_run0 0 0 3 11 (-175535626975972) false).map Grid.toRows)
private def box27690_7_gram1_left : Option (Grid 12) := box27690_7_gram1_leftRows.map Grid.ofRows
private theorem box27690_7_gram1_left_eq : splitChild? row27690Orientation.signs box27690_7_gram1_run0 0 0 3 11 (-175535626975972) false = box27690_7_gram1_left := by decide +kernel

private def box27690_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27690Orientation.signs box27690_7_gram1_run0 0 0 3 11 (-175535626975972) true).map Grid.toRows)
private def box27690_7_gram1_right : Option (Grid 12) := box27690_7_gram1_rightRows.map Grid.ofRows
private theorem box27690_7_gram1_right_eq : splitChild? row27690Orientation.signs box27690_7_gram1_run0 0 0 3 11 (-175535626975972) true = box27690_7_gram1_right := by decide +kernel

private def box27690_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_7_gram1_left.bind (run row27690Orientation.signs 32 0xb74343b973b843a7b39797b4b49343b9a3b873b8a4b7b39797b4b49343a7b39743b973b8a4b7b39797b4b490403143b9a4b884b743b7b49097a3b083b0738073a3b873b8))).map Grid.toRows)
private def box27690_7_gram2_run0 : Option (Grid 12) := box27690_7_gram2_run0Rows.map Grid.ofRows
private theorem box27690_7_gram2_run0_eq : (box27690_7_gram1_left.bind (run row27690Orientation.signs 32 0xb74343b973b843a7b39797b4b49343b9a3b873b8a4b7b39797b4b49343a7b39743b973b8a4b7b39797b4b490403143b9a4b884b743b7b49097a3b083b0738073a3b873b8)) = box27690_7_gram2_run0 := by decide +kernel

private def box27690_7_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_7_gram2_run0.bind (run row27690Orientation.signs 2 0xb74343b9))).map Grid.toRows)
private def box27690_7_gram2_run32 : Option (Grid 12) := box27690_7_gram2_run32Rows.map Grid.ofRows
private theorem box27690_7_gram2_run32_eq : (box27690_7_gram2_run0.bind (run row27690Orientation.signs 2 0xb74343b9)) = box27690_7_gram2_run32 := by decide +kernel

private theorem box27690_7_gram2_run : box27690_7_gram1_left.bind (run row27690Orientation.signs 34 0xb74343b973b843a7b39797b4b49343b9a3b873b8a4b7b39797b4b49343a7b39743b973b8a4b7b39797b4b490403143b9a4b884b743b7b49097a3b083b0738073a3b873b8) = box27690_7_gram2_run32 :=
  run_from_eq row27690Orientation.signs 32 2 0xb74343b973b843a7b39797b4b49343b9a3b873b8a4b7b39797b4b49343a7b39743b973b8a4b7b39797b4b490403143b9a4b884b743b7b49097a3b083b0738073a3b873b8 box27690_7_gram2_run0_eq (box27690_7_gram2_run32_eq)

def box27690_7_gram2 : Tree 12 := .close 34 0xb74343b973b843a7b39797b4b49343b9a3b873b8a4b7b39797b4b49343a7b39743b973b8a4b7b39797b4b490403143b9a4b884b743b7b49097a3b083b0738073a3b873b8
private theorem box27690_7_gram2_checked : box27690_7_gram2.checkToFrom row27690Orientation.signs (fun _ => false) box27690_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box27690_7_gram2_run (by decide +kernel)

private def box27690_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_7_gram1_right.bind (run row27690Orientation.signs 11 0x76b2b276638563b9968595a39583a3b895b698b3b573))).map Grid.toRows)
private def box27690_7_gram3_run0 : Option (Grid 12) := box27690_7_gram3_run0Rows.map Grid.ofRows
private theorem box27690_7_gram3_run0_eq : (box27690_7_gram1_right.bind (run row27690Orientation.signs 11 0x76b2b276638563b9968595a39583a3b895b698b3b573)) = box27690_7_gram3_run0 := by decide +kernel

private theorem box27690_7_gram3_run : box27690_7_gram1_right.bind (run row27690Orientation.signs 11 0x76b2b276638563b9968595a39583a3b895b698b3b573) = box27690_7_gram3_run0 :=
  box27690_7_gram3_run0_eq

private def box27690_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27690Orientation.signs box27690_7_gram3_run0 0 0 3 11 (-158454011639238) false).map Grid.toRows)
private def box27690_7_gram3_left : Option (Grid 12) := box27690_7_gram3_leftRows.map Grid.ofRows
private theorem box27690_7_gram3_left_eq : splitChild? row27690Orientation.signs box27690_7_gram3_run0 0 0 3 11 (-158454011639238) false = box27690_7_gram3_left := by decide +kernel

private def box27690_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27690Orientation.signs box27690_7_gram3_run0 0 0 3 11 (-158454011639238) true).map Grid.toRows)
private def box27690_7_gram3_right : Option (Grid 12) := box27690_7_gram3_rightRows.map Grid.ofRows
private theorem box27690_7_gram3_right_eq : splitChild? row27690Orientation.signs box27690_7_gram3_run0 0 0 3 11 (-158454011639238) true = box27690_7_gram3_right := by decide +kernel

private def box27690_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_7_gram3_left.bind (run row27690Orientation.signs 32 0xa05143b9a4b743a79586b276638570b496a376a3b493a193b073a6539143b043403185baa4b743a7b49343b9a4b743a7b5a3b493a49343a743b9a9b8a4b7b497a47597b398a397a395a375a3543143b9a3b873b8b49798b397b3))).map Grid.toRows)
private def box27690_7_gram4_run0 : Option (Grid 12) := box27690_7_gram4_run0Rows.map Grid.ofRows
private theorem box27690_7_gram4_run0_eq : (box27690_7_gram3_left.bind (run row27690Orientation.signs 32 0xa05143b9a4b743a79586b276638570b496a376a3b493a193b073a6539143b043403185baa4b743a7b49343b9a4b743a7b5a3b493a49343a743b9a9b8a4b7b497a47597b398a397a395a375a3543143b9a3b873b8b49798b397b3)) = box27690_7_gram4_run0 := by decide +kernel

private def box27690_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_7_gram4_run0.bind (run row27690Orientation.signs 13 0xa05143b9a4b743a79586b276638570b496a376a3b493a193b073))).map Grid.toRows)
private def box27690_7_gram4_run32 : Option (Grid 12) := box27690_7_gram4_run32Rows.map Grid.ofRows
private theorem box27690_7_gram4_run32_eq : (box27690_7_gram4_run0.bind (run row27690Orientation.signs 13 0xa05143b9a4b743a79586b276638570b496a376a3b493a193b073)) = box27690_7_gram4_run32 := by decide +kernel

private theorem box27690_7_gram4_run : box27690_7_gram3_left.bind (run row27690Orientation.signs 45 0xa05143b9a4b743a79586b276638570b496a376a3b493a193b073a6539143b043403185baa4b743a7b49343b9a4b743a7b5a3b493a49343a743b9a9b8a4b7b497a47597b398a397a395a375a3543143b9a3b873b8b49798b397b3) = box27690_7_gram4_run32 :=
  run_from_eq row27690Orientation.signs 32 13 0xa05143b9a4b743a79586b276638570b496a376a3b493a193b073a6539143b043403185baa4b743a7b49343b9a4b743a7b5a3b493a49343a743b9a9b8a4b7b497a47597b398a397a395a375a3543143b9a3b873b8b49798b397b3 box27690_7_gram4_run0_eq (box27690_7_gram4_run32_eq)

private def box27690_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27690Orientation.signs box27690_7_gram4_run32 0 0 3 11 (-166994819307605) false).map Grid.toRows)
private def box27690_7_gram4_left : Option (Grid 12) := box27690_7_gram4_leftRows.map Grid.ofRows
private theorem box27690_7_gram4_left_eq : splitChild? row27690Orientation.signs box27690_7_gram4_run32 0 0 3 11 (-166994819307605) false = box27690_7_gram4_left := by decide +kernel

private def box27690_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27690Orientation.signs box27690_7_gram4_run32 0 0 3 11 (-166994819307605) true).map Grid.toRows)
private def box27690_7_gram4_right : Option (Grid 12) := box27690_7_gram4_rightRows.map Grid.ofRows
private theorem box27690_7_gram4_right_eq : splitChild? row27690Orientation.signs box27690_7_gram4_run32 0 0 3 11 (-166994819307605) true = box27690_7_gram4_right := by decide +kernel

private def box27690_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_7_gram4_left.bind (run row27690Orientation.signs 26 0x10636372607276b1327063b960b961a571b470b490a3b493b193a193b073a0739143b043a04343b9a9b8a3b873b8a69898b3b493))).map Grid.toRows)
private def box27690_7_gram5_run0 : Option (Grid 12) := box27690_7_gram5_run0Rows.map Grid.ofRows
private theorem box27690_7_gram5_run0_eq : (box27690_7_gram4_left.bind (run row27690Orientation.signs 26 0x10636372607276b1327063b960b961a571b470b490a3b493b193a193b073a0739143b043a04343b9a9b8a3b873b8a69898b3b493)) = box27690_7_gram5_run0 := by decide +kernel

private theorem box27690_7_gram5_run : box27690_7_gram4_left.bind (run row27690Orientation.signs 26 0x10636372607276b1327063b960b961a571b470b490a3b493b193a193b073a0739143b043a04343b9a9b8a3b873b8a69898b3b493) = box27690_7_gram5_run0 :=
  box27690_7_gram5_run0_eq

def box27690_7_gram5 : Tree 12 := .close 26 0x10636372607276b1327063b960b961a571b470b490a3b493b193a193b073a0739143b043a04343b9a9b8a3b873b8a69898b3b493
private theorem box27690_7_gram5_checked : box27690_7_gram5.checkToFrom row27690Orientation.signs (fun _ => false) box27690_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box27690_7_gram5_run (by decide +kernel)

private def box27690_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_7_gram4_right.bind (run row27690Orientation.signs 32 0x10636372607232a063b960b932b7b27661a5968570b486a376a395a390a3b493a193a673a273b073a073a65391434031327085ba63b943b9a9b8a3b873b843a79586968570b498b3b5a3b493b073b04376b24031))).map Grid.toRows)
private def box27690_7_gram6_run0 : Option (Grid 12) := box27690_7_gram6_run0Rows.map Grid.ofRows
private theorem box27690_7_gram6_run0_eq : (box27690_7_gram4_right.bind (run row27690Orientation.signs 32 0x10636372607232a063b960b932b7b27661a5968570b486a376a395a390a3b493a193a673a273b073a073a65391434031327085ba63b943b9a9b8a3b873b843a79586968570b498b3b5a3b493b073b04376b24031)) = box27690_7_gram6_run0 := by decide +kernel

private def box27690_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_7_gram6_run0.bind (run row27690Orientation.signs 10 0x10636372607232a063b960b932b7b27661a59685))).map Grid.toRows)
private def box27690_7_gram6_run32 : Option (Grid 12) := box27690_7_gram6_run32Rows.map Grid.ofRows
private theorem box27690_7_gram6_run32_eq : (box27690_7_gram6_run0.bind (run row27690Orientation.signs 10 0x10636372607232a063b960b932b7b27661a59685)) = box27690_7_gram6_run32 := by decide +kernel

private theorem box27690_7_gram6_run : box27690_7_gram4_right.bind (run row27690Orientation.signs 42 0x10636372607232a063b960b932b7b27661a5968570b486a376a395a390a3b493a193a673a273b073a073a65391434031327085ba63b943b9a9b8a3b873b843a79586968570b498b3b5a3b493b073b04376b24031) = box27690_7_gram6_run32 :=
  run_from_eq row27690Orientation.signs 32 10 0x10636372607232a063b960b932b7b27661a5968570b486a376a395a390a3b493a193a673a273b073a073a65391434031327085ba63b943b9a9b8a3b873b843a79586968570b498b3b5a3b493b073b04376b24031 box27690_7_gram6_run0_eq (box27690_7_gram6_run32_eq)

def box27690_7_gram6 : Tree 12 := .close 42 0x10636372607232a063b960b932b7b27661a5968570b486a376a395a390a3b493a193a673a273b073a073a65391434031327085ba63b943b9a9b8a3b873b843a79586968570b498b3b5a3b493b073b04376b24031
private theorem box27690_7_gram6_checked : box27690_7_gram6.checkToFrom row27690Orientation.signs (fun _ => false) box27690_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box27690_7_gram6_run (by decide +kernel)

def box27690_7_gram4 : Tree 12 := .split 45 0xa05143b9a4b743a79586b276638570b496a376a3b493a193b073a6539143b043403185baa4b743a7b49343b9a4b743a7b5a3b493a49343a743b9a9b8a4b7b497a47597b398a397a395a375a3543143b9a3b873b8b49798b397b3 3 11 (-166994819307605) box27690_7_gram5 box27690_7_gram6
private theorem box27690_7_gram4_checked : box27690_7_gram4.checkToFrom row27690Orientation.signs (fun _ => false) box27690_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box27690_7_gram4_run box27690_7_gram4_left_eq box27690_7_gram4_right_eq box27690_7_gram5_checked box27690_7_gram6_checked

private def box27690_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_7_gram3_right.bind (run row27690Orientation.signs 32 0x532121305320321032b7528752b6b27675a3507376b2703253212130321076ba85baa6b782b732b75287b27676a3b5a3a673a65376b25341213085ba82ba63b954b7a2b732b743a7b27696a376a3b5a375a3a65363b9a3b873b8))).map Grid.toRows)
private def box27690_7_gram7_run0 : Option (Grid 12) := box27690_7_gram7_run0Rows.map Grid.ofRows
private theorem box27690_7_gram7_run0_eq : (box27690_7_gram3_right.bind (run row27690Orientation.signs 32 0x532121305320321032b7528752b6b27675a3507376b2703253212130321076ba85baa6b782b732b75287b27676a3b5a3a673a65376b25341213085ba82ba63b954b7a2b732b743a7b27696a376a3b5a375a3a65363b9a3b873b8)) = box27690_7_gram7_run0 := by decide +kernel

private def box27690_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_7_gram7_run0.bind (run row27690Orientation.signs 13 0x532121305320321032b7528752b6b27675a3507376b270325321))).map Grid.toRows)
private def box27690_7_gram7_run32 : Option (Grid 12) := box27690_7_gram7_run32Rows.map Grid.ofRows
private theorem box27690_7_gram7_run32_eq : (box27690_7_gram7_run0.bind (run row27690Orientation.signs 13 0x532121305320321032b7528752b6b27675a3507376b270325321)) = box27690_7_gram7_run32 := by decide +kernel

private theorem box27690_7_gram7_run : box27690_7_gram3_right.bind (run row27690Orientation.signs 45 0x532121305320321032b7528752b6b27675a3507376b2703253212130321076ba85baa6b782b732b75287b27676a3b5a3a673a65376b25341213085ba82ba63b954b7a2b732b743a7b27696a376a3b5a375a3a65363b9a3b873b8) = box27690_7_gram7_run32 :=
  run_from_eq row27690Orientation.signs 32 13 0x532121305320321032b7528752b6b27675a3507376b2703253212130321076ba85baa6b782b732b75287b27676a3b5a3a673a65376b25341213085ba82ba63b954b7a2b732b743a7b27696a376a3b5a375a3a65363b9a3b873b8 box27690_7_gram7_run0_eq (box27690_7_gram7_run32_eq)

def box27690_7_gram7 : Tree 12 := .close 45 0x532121305320321032b7528752b6b27675a3507376b2703253212130321076ba85baa6b782b732b75287b27676a3b5a3a673a65376b25341213085ba82ba63b954b7a2b732b743a7b27696a376a3b5a375a3a65363b9a3b873b8
private theorem box27690_7_gram7_checked : box27690_7_gram7.checkToFrom row27690Orientation.signs (fun _ => false) box27690_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box27690_7_gram7_run (by decide +kernel)

def box27690_7_gram3 : Tree 12 := .split 11 0x76b2b276638563b9968595a39583a3b895b698b3b573 3 11 (-158454011639238) box27690_7_gram4 box27690_7_gram7
private theorem box27690_7_gram3_checked : box27690_7_gram3.checkToFrom row27690Orientation.signs (fun _ => false) box27690_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27690_7_gram3_run box27690_7_gram3_left_eq box27690_7_gram3_right_eq box27690_7_gram4_checked box27690_7_gram7_checked

def box27690_7_gram1 : Tree 12 := .split 2 0x75a373b8 3 11 (-175535626975972) box27690_7_gram2 box27690_7_gram3
private theorem box27690_7_gram1_checked : box27690_7_gram1.checkToFrom row27690Orientation.signs (fun _ => false) box27690_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27690_7_gram1_run box27690_7_gram1_left_eq box27690_7_gram1_right_eq box27690_7_gram2_checked box27690_7_gram3_checked

private def box27690_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_7_gram0_right.bind (run row27690Orientation.signs 32 0x735252312130321075ba52b732b7b5767385b5a376b2b26153412130321085ba75baa3b832b7b387b276b1a573856185b18476a3b5a354a3a1938193a653914376b24351534121b0213085ba63b9a3b8a9b732b784a743a7b387b27691a5a68596857685738563856375b175b184b084805498b397a3b5a395a354a3a193a45391539143b04350434351543185ba75ba53ba63b9a3b8a9b784b754b743a7b38796857385b47597a3b5a395a375a395839541543153baa3b898b7b5a743a7b397738575a373b9a3b873b897b4918498b3b093))).map Grid.toRows)
private def box27690_7_gram8_run0 : Option (Grid 12) := box27690_7_gram8_run0Rows.map Grid.ofRows
private theorem box27690_7_gram8_run0_eq : (box27690_7_gram0_right.bind (run row27690Orientation.signs 32 0x735252312130321075ba52b732b7b5767385b5a376b2b26153412130321085ba75baa3b832b7b387b276b1a573856185b18476a3b5a354a3a1938193a653914376b24351534121b0213085ba63b9a3b8a9b732b784a743a7b387b27691a5a68596857685738563856375b175b184b084805498b397a3b5a395a354a3a193a45391539143b04350434351543185ba75ba53ba63b9a3b8a9b784b754b743a7b38796857385b47597a3b5a395a375a395839541543153baa3b898b7b5a743a7b397738575a373b9a3b873b897b4918498b3b093)) = box27690_7_gram8_run0 := by decide +kernel

private def box27690_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_7_gram8_run0.bind (run row27690Orientation.signs 32 0x735252312130321075ba52b732b7b5767385b5a376b2b26153412130321085ba75baa3b832b7b387b276b1a573856185b18476a3b5a354a3a1938193a653914376b24351534121b0213085ba63b9a3b8a9b732b784a743a7b387b27691a5a68596857685738563856375b175b184b084805498b397a3b5a395a354a3a193a45391539143b04350434351543185ba75ba53ba))).map Grid.toRows)
private def box27690_7_gram8_run32 : Option (Grid 12) := box27690_7_gram8_run32Rows.map Grid.ofRows
private theorem box27690_7_gram8_run32_eq : (box27690_7_gram8_run0.bind (run row27690Orientation.signs 32 0x735252312130321075ba52b732b7b5767385b5a376b2b26153412130321085ba75baa3b832b7b387b276b1a573856185b18476a3b5a354a3a1938193a653914376b24351534121b0213085ba63b9a3b8a9b732b784a743a7b387b27691a5a68596857685738563856375b175b184b084805498b397a3b5a395a354a3a193a45391539143b04350434351543185ba75ba53ba)) = box27690_7_gram8_run32 := by decide +kernel

private def box27690_7_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_7_gram8_run32.bind (run row27690Orientation.signs 32 0x735252312130321075ba52b732b7b5767385b5a376b2b26153412130321085ba75baa3b832b7b387b276b1a573856185b18476a3b5a354a3a1938193a653914376b24351534121b0213085ba63b9a3b8a9b7))).map Grid.toRows)
private def box27690_7_gram8_run64 : Option (Grid 12) := box27690_7_gram8_run64Rows.map Grid.ofRows
private theorem box27690_7_gram8_run64_eq : (box27690_7_gram8_run32.bind (run row27690Orientation.signs 32 0x735252312130321075ba52b732b7b5767385b5a376b2b26153412130321085ba75baa3b832b7b387b276b1a573856185b18476a3b5a354a3a1938193a653914376b24351534121b0213085ba63b9a3b8a9b7)) = box27690_7_gram8_run64 := by decide +kernel

private def box27690_7_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_7_gram8_run64.bind (run row27690Orientation.signs 9 0x735252312130321075ba52b732b7b5767385))).map Grid.toRows)
private def box27690_7_gram8_run96 : Option (Grid 12) := box27690_7_gram8_run96Rows.map Grid.ofRows
private theorem box27690_7_gram8_run96_eq : (box27690_7_gram8_run64.bind (run row27690Orientation.signs 9 0x735252312130321075ba52b732b7b5767385)) = box27690_7_gram8_run96 := by decide +kernel

private theorem box27690_7_gram8_run : box27690_7_gram0_right.bind (run row27690Orientation.signs 105 0x735252312130321075ba52b732b7b5767385b5a376b2b26153412130321085ba75baa3b832b7b387b276b1a573856185b18476a3b5a354a3a1938193a653914376b24351534121b0213085ba63b9a3b8a9b732b784a743a7b387b27691a5a68596857685738563856375b175b184b084805498b397a3b5a395a354a3a193a45391539143b04350434351543185ba75ba53ba63b9a3b8a9b784b754b743a7b38796857385b47597a3b5a395a375a395839541543153baa3b898b7b5a743a7b397738575a373b9a3b873b897b4918498b3b093) = box27690_7_gram8_run96 :=
  run_from_eq row27690Orientation.signs 32 73 0x735252312130321075ba52b732b7b5767385b5a376b2b26153412130321085ba75baa3b832b7b387b276b1a573856185b18476a3b5a354a3a1938193a653914376b24351534121b0213085ba63b9a3b8a9b732b784a743a7b387b27691a5a68596857685738563856375b175b184b084805498b397a3b5a395a354a3a193a45391539143b04350434351543185ba75ba53ba63b9a3b8a9b784b754b743a7b38796857385b47597a3b5a395a375a395839541543153baa3b898b7b5a743a7b397738575a373b9a3b873b897b4918498b3b093 box27690_7_gram8_run0_eq (run_from_eq row27690Orientation.signs 32 41 0x735252312130321075ba52b732b7b5767385b5a376b2b26153412130321085ba75baa3b832b7b387b276b1a573856185b18476a3b5a354a3a1938193a653914376b24351534121b0213085ba63b9a3b8a9b732b784a743a7b387b27691a5a68596857685738563856375b175b184b084805498b397a3b5a395a354a3a193a45391539143b04350434351543185ba75ba53ba box27690_7_gram8_run32_eq (run_from_eq row27690Orientation.signs 32 9 0x735252312130321075ba52b732b7b5767385b5a376b2b26153412130321085ba75baa3b832b7b387b276b1a573856185b18476a3b5a354a3a1938193a653914376b24351534121b0213085ba63b9a3b8a9b7 box27690_7_gram8_run64_eq (box27690_7_gram8_run96_eq)))

def box27690_7_gram8 : Tree 12 := .close 105 0x735252312130321075ba52b732b7b5767385b5a376b2b26153412130321085ba75baa3b832b7b387b276b1a573856185b18476a3b5a354a3a1938193a653914376b24351534121b0213085ba63b9a3b8a9b732b784a743a7b387b27691a5a68596857685738563856375b175b184b084805498b397a3b5a395a354a3a193a45391539143b04350434351543185ba75ba53ba63b9a3b8a9b784b754b743a7b38796857385b47597a3b5a395a375a395839541543153baa3b898b7b5a743a7b397738575a373b9a3b873b897b4918498b3b093
private theorem box27690_7_gram8_checked : box27690_7_gram8.checkToFrom row27690Orientation.signs (fun _ => false) box27690_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box27690_7_gram8_run (by decide +kernel)

def box27690_7_gram0 : Tree 12 := .split 8 0x76b273a996b7a4b7b3977586b2765481 3 11 (-141372396302504) box27690_7_gram1 box27690_7_gram8
private theorem box27690_7_gram0_checked : box27690_7_gram0.checkToFrom row27690Orientation.signs (fun _ => false) box27690_7_start = true :=
  Tree.checkToFrom_split_eq box27690_7_gram0_run box27690_7_gram0_left_eq box27690_7_gram0_right_eq box27690_7_gram1_checked box27690_7_gram8_checked

def box27690_7 : CoherenceTree 12 := .box box27690_7_gram0

theorem box27690_7_checked : box27690_7.withAngles row27690Pattern row27690Orientation.signs row27690Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27690Pattern) (s := row27690Orientation.signs) (cuts := row27690Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27690_7_gram0)
    box27690_7_start_eq box27690_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
