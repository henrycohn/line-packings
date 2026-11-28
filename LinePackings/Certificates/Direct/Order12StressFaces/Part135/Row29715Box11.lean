module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29715 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29715_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29715Pattern row29715Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box29715_11_start : Option (Grid 12) := box29715_11_startRows.map Grid.ofRows
private theorem box29715_11_start_eq : (some (angleStart row29715Pattern row29715Cuts (208221114021707, 208590549928640))) = box29715_11_start := by decide +kernel

private def box29715_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_start.bind (run row29715Orientation.signs 4 0x4391213032109486))).map Grid.toRows)
private def box29715_11_gram0_run0 : Option (Grid 12) := box29715_11_gram0_run0Rows.map Grid.ofRows
private theorem box29715_11_gram0_run0_eq : (box29715_11_start.bind (run row29715Orientation.signs 4 0x4391213032109486)) = box29715_11_gram0_run0 := by decide +kernel

private theorem box29715_11_gram0_run : box29715_11_start.bind (run row29715Orientation.signs 4 0x4391213032109486) = box29715_11_gram0_run0 :=
  box29715_11_gram0_run0_eq

private def box29715_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram0_run0 0 0 2 4 (-108322408714608) false).map Grid.toRows)
private def box29715_11_gram0_left : Option (Grid 12) := box29715_11_gram0_leftRows.map Grid.ofRows
private theorem box29715_11_gram0_left_eq : splitChild? row29715Orientation.signs box29715_11_gram0_run0 0 0 2 4 (-108322408714608) false = box29715_11_gram0_left := by decide +kernel

private def box29715_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram0_run0 0 0 2 4 (-108322408714608) true).map Grid.toRows)
private def box29715_11_gram0_right : Option (Grid 12) := box29715_11_gram0_rightRows.map Grid.ofRows
private theorem box29715_11_gram0_right_eq : splitChild? row29715Orientation.signs box29715_11_gram0_run0 0 0 2 4 (-108322408714608) true = box29715_11_gram0_right := by decide +kernel

private def box29715_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram0_left.bind (run row29715Orientation.signs 1 0x2140))).map Grid.toRows)
private def box29715_11_gram1_run0 : Option (Grid 12) := box29715_11_gram1_run0Rows.map Grid.ofRows
private theorem box29715_11_gram1_run0_eq : (box29715_11_gram0_left.bind (run row29715Orientation.signs 1 0x2140)) = box29715_11_gram1_run0 := by decide +kernel

private theorem box29715_11_gram1_run : box29715_11_gram0_left.bind (run row29715Orientation.signs 1 0x2140) = box29715_11_gram1_run0 :=
  box29715_11_gram1_run0_eq

private def box29715_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram1_run0 0 0 1 2 (82466081048966) false).map Grid.toRows)
private def box29715_11_gram1_left : Option (Grid 12) := box29715_11_gram1_leftRows.map Grid.ofRows
private theorem box29715_11_gram1_left_eq : splitChild? row29715Orientation.signs box29715_11_gram1_run0 0 0 1 2 (82466081048966) false = box29715_11_gram1_left := by decide +kernel

private def box29715_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram1_run0 0 0 1 2 (82466081048966) true).map Grid.toRows)
private def box29715_11_gram1_right : Option (Grid 12) := box29715_11_gram1_rightRows.map Grid.ofRows
private theorem box29715_11_gram1_right_eq : splitChild? row29715Orientation.signs box29715_11_gram1_run0 0 0 1 2 (82466081048966) true = box29715_11_gram1_right := by decide +kernel

private def box29715_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram1_left.bind (run row29715Orientation.signs 1 0x4251))).map Grid.toRows)
private def box29715_11_gram2_run0 : Option (Grid 12) := box29715_11_gram2_run0Rows.map Grid.ofRows
private theorem box29715_11_gram2_run0_eq : (box29715_11_gram1_left.bind (run row29715Orientation.signs 1 0x4251)) = box29715_11_gram2_run0 := by decide +kernel

private theorem box29715_11_gram2_run : box29715_11_gram1_left.bind (run row29715Orientation.signs 1 0x4251) = box29715_11_gram2_run0 :=
  box29715_11_gram2_run0_eq

private def box29715_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram2_run0 0 0 2 4 (-137635575664422) false).map Grid.toRows)
private def box29715_11_gram2_left : Option (Grid 12) := box29715_11_gram2_leftRows.map Grid.ofRows
private theorem box29715_11_gram2_left_eq : splitChild? row29715Orientation.signs box29715_11_gram2_run0 0 0 2 4 (-137635575664422) false = box29715_11_gram2_left := by decide +kernel

private def box29715_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram2_run0 0 0 2 4 (-137635575664422) true).map Grid.toRows)
private def box29715_11_gram2_right : Option (Grid 12) := box29715_11_gram2_rightRows.map Grid.ofRows
private theorem box29715_11_gram2_right_eq : splitChild? row29715Orientation.signs box29715_11_gram2_run0 0 0 2 4 (-137635575664422) true = box29715_11_gram2_right := by decide +kernel

private def box29715_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram2_left.bind (run row29715Orientation.signs 5 0x97848742614260425042))).map Grid.toRows)
private def box29715_11_gram3_run0 : Option (Grid 12) := box29715_11_gram3_run0Rows.map Grid.ofRows
private theorem box29715_11_gram3_run0_eq : (box29715_11_gram2_left.bind (run row29715Orientation.signs 5 0x97848742614260425042)) = box29715_11_gram3_run0 := by decide +kernel

private theorem box29715_11_gram3_run : box29715_11_gram2_left.bind (run row29715Orientation.signs 5 0x97848742614260425042) = box29715_11_gram3_run0 :=
  box29715_11_gram3_run0_eq

private def box29715_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram3_run0 0 0 1 2 (54527121266712) false).map Grid.toRows)
private def box29715_11_gram3_left : Option (Grid 12) := box29715_11_gram3_leftRows.map Grid.ofRows
private theorem box29715_11_gram3_left_eq : splitChild? row29715Orientation.signs box29715_11_gram3_run0 0 0 1 2 (54527121266712) false = box29715_11_gram3_left := by decide +kernel

private def box29715_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram3_run0 0 0 1 2 (54527121266712) true).map Grid.toRows)
private def box29715_11_gram3_right : Option (Grid 12) := box29715_11_gram3_rightRows.map Grid.ofRows
private theorem box29715_11_gram3_right_eq : splitChild? row29715Orientation.signs box29715_11_gram3_run0 0 0 1 2 (54527121266712) true = box29715_11_gram3_right := by decide +kernel

private def box29715_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram3_left.bind (run row29715Orientation.signs 8 0x81548521815485218572874242515241))).map Grid.toRows)
private def box29715_11_gram4_run0 : Option (Grid 12) := box29715_11_gram4_run0Rows.map Grid.ofRows
private theorem box29715_11_gram4_run0_eq : (box29715_11_gram3_left.bind (run row29715Orientation.signs 8 0x81548521815485218572874242515241)) = box29715_11_gram4_run0 := by decide +kernel

private theorem box29715_11_gram4_run : box29715_11_gram3_left.bind (run row29715Orientation.signs 8 0x81548521815485218572874242515241) = box29715_11_gram4_run0 :=
  box29715_11_gram4_run0_eq

private def box29715_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram4_run0 0 0 1 2 (40557641375585) false).map Grid.toRows)
private def box29715_11_gram4_left : Option (Grid 12) := box29715_11_gram4_leftRows.map Grid.ofRows
private theorem box29715_11_gram4_left_eq : splitChild? row29715Orientation.signs box29715_11_gram4_run0 0 0 1 2 (40557641375585) false = box29715_11_gram4_left := by decide +kernel

private def box29715_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram4_run0 0 0 1 2 (40557641375585) true).map Grid.toRows)
private def box29715_11_gram4_right : Option (Grid 12) := box29715_11_gram4_rightRows.map Grid.ofRows
private theorem box29715_11_gram4_right_eq : splitChild? row29715Orientation.signs box29715_11_gram4_run0 0 0 1 2 (40557641375585) true = box29715_11_gram4_right := by decide +kernel

private def box29715_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram4_left.bind (run row29715Orientation.signs 32 0x824343828372437287314370713073ba83b983753275b36575848154b7938573738270629781b82173ba83b963878375b365b7937683738291329781b28173ba83b9639783753275b36597a3738271529132b891b78197819281437173ba83b96397a97583757584815497a37382a95271529132b891b78197819281b82195218521832173ba83b9a2757584815471529132b891b291b7819281b8218521b36575848154a253b891b291852153216310b265b16576848154718285727152874292814251405152418521502161203210))).map Grid.toRows)
private def box29715_11_gram5_run0 : Option (Grid 12) := box29715_11_gram5_run0Rows.map Grid.ofRows
private theorem box29715_11_gram5_run0_eq : (box29715_11_gram4_left.bind (run row29715Orientation.signs 32 0x824343828372437287314370713073ba83b983753275b36575848154b7938573738270629781b82173ba83b963878375b365b7937683738291329781b28173ba83b9639783753275b36597a3738271529132b891b78197819281437173ba83b96397a97583757584815497a37382a95271529132b891b78197819281b82195218521832173ba83b9a2757584815471529132b891b291b7819281b8218521b36575848154a253b891b291852153216310b265b16576848154718285727152874292814251405152418521502161203210)) = box29715_11_gram5_run0 := by decide +kernel

private def box29715_11_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram5_run0.bind (run row29715Orientation.signs 32 0x824343828372437287314370713073ba83b983753275b36575848154b7938573738270629781b82173ba83b963878375b365b7937683738291329781b28173ba83b9639783753275b36597a3738271529132b891b78197819281437173ba83b96397a97583757584815497a37382a95271529132b891b78197819281b82195218521832173ba83b9a275758481547152))).map Grid.toRows)
private def box29715_11_gram5_run32 : Option (Grid 12) := box29715_11_gram5_run32Rows.map Grid.ofRows
private theorem box29715_11_gram5_run32_eq : (box29715_11_gram5_run0.bind (run row29715Orientation.signs 32 0x824343828372437287314370713073ba83b983753275b36575848154b7938573738270629781b82173ba83b963878375b365b7937683738291329781b28173ba83b9639783753275b36597a3738271529132b891b78197819281437173ba83b96397a97583757584815497a37382a95271529132b891b78197819281b82195218521832173ba83b9a275758481547152)) = box29715_11_gram5_run32 := by decide +kernel

private def box29715_11_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram5_run32.bind (run row29715Orientation.signs 32 0x824343828372437287314370713073ba83b983753275b36575848154b7938573738270629781b82173ba83b963878375b365b7937683738291329781b28173ba83b9639783753275b36597a373827152))).map Grid.toRows)
private def box29715_11_gram5_run64 : Option (Grid 12) := box29715_11_gram5_run64Rows.map Grid.ofRows
private theorem box29715_11_gram5_run64_eq : (box29715_11_gram5_run32.bind (run row29715Orientation.signs 32 0x824343828372437287314370713073ba83b983753275b36575848154b7938573738270629781b82173ba83b963878375b365b7937683738291329781b28173ba83b9639783753275b36597a373827152)) = box29715_11_gram5_run64 := by decide +kernel

private def box29715_11_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram5_run64.bind (run row29715Orientation.signs 8 0x824343828372437287314370713073ba))).map Grid.toRows)
private def box29715_11_gram5_run96 : Option (Grid 12) := box29715_11_gram5_run96Rows.map Grid.ofRows
private theorem box29715_11_gram5_run96_eq : (box29715_11_gram5_run64.bind (run row29715Orientation.signs 8 0x824343828372437287314370713073ba)) = box29715_11_gram5_run96 := by decide +kernel

private theorem box29715_11_gram5_run : box29715_11_gram4_left.bind (run row29715Orientation.signs 104 0x824343828372437287314370713073ba83b983753275b36575848154b7938573738270629781b82173ba83b963878375b365b7937683738291329781b28173ba83b9639783753275b36597a3738271529132b891b78197819281437173ba83b96397a97583757584815497a37382a95271529132b891b78197819281b82195218521832173ba83b9a2757584815471529132b891b291b7819281b8218521b36575848154a253b891b291852153216310b265b16576848154718285727152874292814251405152418521502161203210) = box29715_11_gram5_run96 :=
  run_from_eq row29715Orientation.signs 32 72 0x824343828372437287314370713073ba83b983753275b36575848154b7938573738270629781b82173ba83b963878375b365b7937683738291329781b28173ba83b9639783753275b36597a3738271529132b891b78197819281437173ba83b96397a97583757584815497a37382a95271529132b891b78197819281b82195218521832173ba83b9a2757584815471529132b891b291b7819281b8218521b36575848154a253b891b291852153216310b265b16576848154718285727152874292814251405152418521502161203210 box29715_11_gram5_run0_eq (run_from_eq row29715Orientation.signs 32 40 0x824343828372437287314370713073ba83b983753275b36575848154b7938573738270629781b82173ba83b963878375b365b7937683738291329781b28173ba83b9639783753275b36597a3738271529132b891b78197819281437173ba83b96397a97583757584815497a37382a95271529132b891b78197819281b82195218521832173ba83b9a275758481547152 box29715_11_gram5_run32_eq (run_from_eq row29715Orientation.signs 32 8 0x824343828372437287314370713073ba83b983753275b36575848154b7938573738270629781b82173ba83b963878375b365b7937683738291329781b28173ba83b9639783753275b36597a373827152 box29715_11_gram5_run64_eq (box29715_11_gram5_run96_eq)))

def box29715_11_gram5 : Tree 12 := .close 104 0x824343828372437287314370713073ba83b983753275b36575848154b7938573738270629781b82173ba83b963878375b365b7937683738291329781b28173ba83b9639783753275b36597a3738271529132b891b78197819281437173ba83b96397a97583757584815497a37382a95271529132b891b78197819281b82195218521832173ba83b9a2757584815471529132b891b291b7819281b8218521b36575848154a253b891b291852153216310b265b16576848154718285727152874292814251405152418521502161203210
private theorem box29715_11_gram5_checked : box29715_11_gram5.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box29715_11_gram5_run (by decide +kernel)

private def box29715_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram4_right.bind (run row29715Orientation.signs 8 0x705475a3735240515241532150213210))).map Grid.toRows)
private def box29715_11_gram6_run0 : Option (Grid 12) := box29715_11_gram6_run0Rows.map Grid.ofRows
private theorem box29715_11_gram6_run0_eq : (box29715_11_gram4_right.bind (run row29715Orientation.signs 8 0x705475a3735240515241532150213210)) = box29715_11_gram6_run0 := by decide +kernel

private theorem box29715_11_gram6_run : box29715_11_gram4_right.bind (run row29715Orientation.signs 8 0x705475a3735240515241532150213210) = box29715_11_gram6_run0 :=
  box29715_11_gram6_run0_eq

def box29715_11_gram6 : Tree 12 := .close 8 0x705475a3735240515241532150213210
private theorem box29715_11_gram6_checked : box29715_11_gram6.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box29715_11_gram6_run (by decide +kernel)

def box29715_11_gram4 : Tree 12 := .split 8 0x81548521815485218572874242515241 1 2 (40557641375585) box29715_11_gram5 box29715_11_gram6
private theorem box29715_11_gram4_checked : box29715_11_gram4.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box29715_11_gram4_run box29715_11_gram4_left_eq box29715_11_gram4_right_eq box29715_11_gram5_checked box29715_11_gram6_checked

private def box29715_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram3_right.bind (run row29715Orientation.signs 2 0x52415210))).map Grid.toRows)
private def box29715_11_gram7_run0 : Option (Grid 12) := box29715_11_gram7_run0Rows.map Grid.ofRows
private theorem box29715_11_gram7_run0_eq : (box29715_11_gram3_right.bind (run row29715Orientation.signs 2 0x52415210)) = box29715_11_gram7_run0 := by decide +kernel

private theorem box29715_11_gram7_run : box29715_11_gram3_right.bind (run row29715Orientation.signs 2 0x52415210) = box29715_11_gram7_run0 :=
  box29715_11_gram7_run0_eq

def box29715_11_gram7 : Tree 12 := .close 2 0x52415210
private theorem box29715_11_gram7_checked : box29715_11_gram7.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box29715_11_gram7_run (by decide +kernel)

def box29715_11_gram3 : Tree 12 := .split 5 0x97848742614260425042 1 2 (54527121266712) box29715_11_gram4 box29715_11_gram7
private theorem box29715_11_gram3_checked : box29715_11_gram3.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box29715_11_gram3_run box29715_11_gram3_left_eq box29715_11_gram3_right_eq box29715_11_gram4_checked box29715_11_gram7_checked

private def box29715_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram2_right.bind (run row29715Orientation.signs 1 0x8742))).map Grid.toRows)
private def box29715_11_gram8_run0 : Option (Grid 12) := box29715_11_gram8_run0Rows.map Grid.ofRows
private theorem box29715_11_gram8_run0_eq : (box29715_11_gram2_right.bind (run row29715Orientation.signs 1 0x8742)) = box29715_11_gram8_run0 := by decide +kernel

private theorem box29715_11_gram8_run : box29715_11_gram2_right.bind (run row29715Orientation.signs 1 0x8742) = box29715_11_gram8_run0 :=
  box29715_11_gram8_run0_eq

private def box29715_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram8_run0 0 0 1 2 (54527121266712) false).map Grid.toRows)
private def box29715_11_gram8_left : Option (Grid 12) := box29715_11_gram8_leftRows.map Grid.ofRows
private theorem box29715_11_gram8_left_eq : splitChild? row29715Orientation.signs box29715_11_gram8_run0 0 0 1 2 (54527121266712) false = box29715_11_gram8_left := by decide +kernel

private def box29715_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram8_run0 0 0 1 2 (54527121266712) true).map Grid.toRows)
private def box29715_11_gram8_right : Option (Grid 12) := box29715_11_gram8_rightRows.map Grid.ofRows
private theorem box29715_11_gram8_right_eq : splitChild? row29715Orientation.signs box29715_11_gram8_run0 0 0 1 2 (54527121266712) true = box29715_11_gram8_right := by decide +kernel

private theorem box29715_11_gram9_run : box29715_11_gram8_left.bind (run row29715Orientation.signs 0 0x0) = box29715_11_gram8_left :=
  run_from_zero row29715Orientation.signs 0 box29715_11_gram8_left

private def box29715_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram8_left 0 0 2 4 (-122978992189515) false).map Grid.toRows)
private def box29715_11_gram9_left : Option (Grid 12) := box29715_11_gram9_leftRows.map Grid.ofRows
private theorem box29715_11_gram9_left_eq : splitChild? row29715Orientation.signs box29715_11_gram8_left 0 0 2 4 (-122978992189515) false = box29715_11_gram9_left := by decide +kernel

private def box29715_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram8_left 0 0 2 4 (-122978992189515) true).map Grid.toRows)
private def box29715_11_gram9_right : Option (Grid 12) := box29715_11_gram9_rightRows.map Grid.ofRows
private theorem box29715_11_gram9_right_eq : splitChild? row29715Orientation.signs box29715_11_gram8_left 0 0 2 4 (-122978992189515) true = box29715_11_gram9_right := by decide +kernel

private def box29715_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram9_left.bind (run row29715Orientation.signs 2 0x71828742))).map Grid.toRows)
private def box29715_11_gram10_run0 : Option (Grid 12) := box29715_11_gram10_run0Rows.map Grid.ofRows
private theorem box29715_11_gram10_run0_eq : (box29715_11_gram9_left.bind (run row29715Orientation.signs 2 0x71828742)) = box29715_11_gram10_run0 := by decide +kernel

private theorem box29715_11_gram10_run : box29715_11_gram9_left.bind (run row29715Orientation.signs 2 0x71828742) = box29715_11_gram10_run0 :=
  box29715_11_gram10_run0_eq

private def box29715_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram10_run0 0 0 1 2 (40557641375585) false).map Grid.toRows)
private def box29715_11_gram10_left : Option (Grid 12) := box29715_11_gram10_leftRows.map Grid.ofRows
private theorem box29715_11_gram10_left_eq : splitChild? row29715Orientation.signs box29715_11_gram10_run0 0 0 1 2 (40557641375585) false = box29715_11_gram10_left := by decide +kernel

private def box29715_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram10_run0 0 0 1 2 (40557641375585) true).map Grid.toRows)
private def box29715_11_gram10_right : Option (Grid 12) := box29715_11_gram10_rightRows.map Grid.ofRows
private theorem box29715_11_gram10_right_eq : splitChild? row29715Orientation.signs box29715_11_gram10_run0 0 0 1 2 (40557641375585) true = box29715_11_gram10_right := by decide +kernel

private def box29715_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram10_left.bind (run row29715Orientation.signs 32 0x328132ba83b9b397b275a275b3657584817463927182b82185215321b7a0632097ba32ba639752b673a5a275b365b265b16575848174a04376b261927082b062913280b1b28192814051b8218521b3216321532143215021b7a0a470634097ba32ba52b6a275b365b265b1657584a253619271827082b062a952b752913280b1b8919781b28192814051b82195218521b3216321532160215021b7a0634052b6a275b265b1657584817461927182b0629132b891b28192814051b8218521b021602152b6b265b16581746192978271829132b891b2919281639852b6b1658174619271829132b29192814321b16581746192718291324381928183215021b26581747142524161203210))).map Grid.toRows)
private def box29715_11_gram11_run0 : Option (Grid 12) := box29715_11_gram11_run0Rows.map Grid.ofRows
private theorem box29715_11_gram11_run0_eq : (box29715_11_gram10_left.bind (run row29715Orientation.signs 32 0x328132ba83b9b397b275a275b3657584817463927182b82185215321b7a0632097ba32ba639752b673a5a275b365b265b16575848174a04376b261927082b062913280b1b28192814051b8218521b3216321532143215021b7a0a470634097ba32ba52b6a275b365b265b1657584a253619271827082b062a952b752913280b1b8919781b28192814051b82195218521b3216321532160215021b7a0634052b6a275b265b1657584817461927182b0629132b891b28192814051b8218521b021602152b6b265b16581746192978271829132b891b2919281639852b6b1658174619271829132b29192814321b16581746192718291324381928183215021b26581747142524161203210)) = box29715_11_gram11_run0 := by decide +kernel

private def box29715_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram11_run0.bind (run row29715Orientation.signs 32 0x328132ba83b9b397b275a275b3657584817463927182b82185215321b7a0632097ba32ba639752b673a5a275b365b265b16575848174a04376b261927082b062913280b1b28192814051b8218521b3216321532143215021b7a0a470634097ba32ba52b6a275b365b265b1657584a253619271827082b062a952b752913280b1b8919781b28192814051b82195218521b3216321532160215021b7a0634052b6a275b265b1657584817461927182b0629132b891b28192814051b8218521b021602152b6b265b1658174))).map Grid.toRows)
private def box29715_11_gram11_run32 : Option (Grid 12) := box29715_11_gram11_run32Rows.map Grid.ofRows
private theorem box29715_11_gram11_run32_eq : (box29715_11_gram11_run0.bind (run row29715Orientation.signs 32 0x328132ba83b9b397b275a275b3657584817463927182b82185215321b7a0632097ba32ba639752b673a5a275b365b265b16575848174a04376b261927082b062913280b1b28192814051b8218521b3216321532143215021b7a0a470634097ba32ba52b6a275b365b265b1657584a253619271827082b062a952b752913280b1b8919781b28192814051b82195218521b3216321532160215021b7a0634052b6a275b265b1657584817461927182b0629132b891b28192814051b8218521b021602152b6b265b1658174)) = box29715_11_gram11_run32 := by decide +kernel

private def box29715_11_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram11_run32.bind (run row29715Orientation.signs 32 0x328132ba83b9b397b275a275b3657584817463927182b82185215321b7a0632097ba32ba639752b673a5a275b365b265b16575848174a04376b261927082b062913280b1b28192814051b8218521b3216321532143215021b7a0a470634097ba32ba52b6a275b365b265b1657584a253619271827082b062a952b752913280b1b8919781b28192814051))).map Grid.toRows)
private def box29715_11_gram11_run64 : Option (Grid 12) := box29715_11_gram11_run64Rows.map Grid.ofRows
private theorem box29715_11_gram11_run64_eq : (box29715_11_gram11_run32.bind (run row29715Orientation.signs 32 0x328132ba83b9b397b275a275b3657584817463927182b82185215321b7a0632097ba32ba639752b673a5a275b365b265b16575848174a04376b261927082b062913280b1b28192814051b8218521b3216321532143215021b7a0a470634097ba32ba52b6a275b365b265b1657584a253619271827082b062a952b752913280b1b8919781b28192814051)) = box29715_11_gram11_run64 := by decide +kernel

private def box29715_11_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram11_run64.bind (run row29715Orientation.signs 32 0x328132ba83b9b397b275a275b3657584817463927182b82185215321b7a0632097ba32ba639752b673a5a275b365b265b16575848174a04376b261927082b062913280b1b28192814051))).map Grid.toRows)
private def box29715_11_gram11_run96 : Option (Grid 12) := box29715_11_gram11_run96Rows.map Grid.ofRows
private theorem box29715_11_gram11_run96_eq : (box29715_11_gram11_run64.bind (run row29715Orientation.signs 32 0x328132ba83b9b397b275a275b3657584817463927182b82185215321b7a0632097ba32ba639752b673a5a275b365b265b16575848174a04376b261927082b062913280b1b28192814051)) = box29715_11_gram11_run96 := by decide +kernel

private def box29715_11_gram11_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram11_run96.bind (run row29715Orientation.signs 5 0x328132ba83b9b397b275))).map Grid.toRows)
private def box29715_11_gram11_run128 : Option (Grid 12) := box29715_11_gram11_run128Rows.map Grid.ofRows
private theorem box29715_11_gram11_run128_eq : (box29715_11_gram11_run96.bind (run row29715Orientation.signs 5 0x328132ba83b9b397b275)) = box29715_11_gram11_run128 := by decide +kernel

private theorem box29715_11_gram11_run : box29715_11_gram10_left.bind (run row29715Orientation.signs 133 0x328132ba83b9b397b275a275b3657584817463927182b82185215321b7a0632097ba32ba639752b673a5a275b365b265b16575848174a04376b261927082b062913280b1b28192814051b8218521b3216321532143215021b7a0a470634097ba32ba52b6a275b365b265b1657584a253619271827082b062a952b752913280b1b8919781b28192814051b82195218521b3216321532160215021b7a0634052b6a275b265b1657584817461927182b0629132b891b28192814051b8218521b021602152b6b265b16581746192978271829132b891b2919281639852b6b1658174619271829132b29192814321b16581746192718291324381928183215021b26581747142524161203210) = box29715_11_gram11_run128 :=
  run_from_eq row29715Orientation.signs 32 101 0x328132ba83b9b397b275a275b3657584817463927182b82185215321b7a0632097ba32ba639752b673a5a275b365b265b16575848174a04376b261927082b062913280b1b28192814051b8218521b3216321532143215021b7a0a470634097ba32ba52b6a275b365b265b1657584a253619271827082b062a952b752913280b1b8919781b28192814051b82195218521b3216321532160215021b7a0634052b6a275b265b1657584817461927182b0629132b891b28192814051b8218521b021602152b6b265b16581746192978271829132b891b2919281639852b6b1658174619271829132b29192814321b16581746192718291324381928183215021b26581747142524161203210 box29715_11_gram11_run0_eq (run_from_eq row29715Orientation.signs 32 69 0x328132ba83b9b397b275a275b3657584817463927182b82185215321b7a0632097ba32ba639752b673a5a275b365b265b16575848174a04376b261927082b062913280b1b28192814051b8218521b3216321532143215021b7a0a470634097ba32ba52b6a275b365b265b1657584a253619271827082b062a952b752913280b1b8919781b28192814051b82195218521b3216321532160215021b7a0634052b6a275b265b1657584817461927182b0629132b891b28192814051b8218521b021602152b6b265b1658174 box29715_11_gram11_run32_eq (run_from_eq row29715Orientation.signs 32 37 0x328132ba83b9b397b275a275b3657584817463927182b82185215321b7a0632097ba32ba639752b673a5a275b365b265b16575848174a04376b261927082b062913280b1b28192814051b8218521b3216321532143215021b7a0a470634097ba32ba52b6a275b365b265b1657584a253619271827082b062a952b752913280b1b8919781b28192814051 box29715_11_gram11_run64_eq (run_from_eq row29715Orientation.signs 32 5 0x328132ba83b9b397b275a275b3657584817463927182b82185215321b7a0632097ba32ba639752b673a5a275b365b265b16575848174a04376b261927082b062913280b1b28192814051 box29715_11_gram11_run96_eq (box29715_11_gram11_run128_eq))))

def box29715_11_gram11 : Tree 12 := .close 133 0x328132ba83b9b397b275a275b3657584817463927182b82185215321b7a0632097ba32ba639752b673a5a275b365b265b16575848174a04376b261927082b062913280b1b28192814051b8218521b3216321532143215021b7a0a470634097ba32ba52b6a275b365b265b1657584a253619271827082b062a952b752913280b1b8919781b28192814051b82195218521b3216321532160215021b7a0634052b6a275b265b1657584817461927182b0629132b891b28192814051b8218521b021602152b6b265b16581746192978271829132b891b2919281639852b6b1658174619271829132b29192814321b16581746192718291324381928183215021b26581747142524161203210
private theorem box29715_11_gram11_checked : box29715_11_gram11.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box29715_11_gram11_run (by decide +kernel)

private def box29715_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram10_right.bind (run row29715Orientation.signs 8 0x715475a3738271825321524183213210))).map Grid.toRows)
private def box29715_11_gram12_run0 : Option (Grid 12) := box29715_11_gram12_run0Rows.map Grid.ofRows
private theorem box29715_11_gram12_run0_eq : (box29715_11_gram10_right.bind (run row29715Orientation.signs 8 0x715475a3738271825321524183213210)) = box29715_11_gram12_run0 := by decide +kernel

private theorem box29715_11_gram12_run : box29715_11_gram10_right.bind (run row29715Orientation.signs 8 0x715475a3738271825321524183213210) = box29715_11_gram12_run0 :=
  box29715_11_gram12_run0_eq

def box29715_11_gram12 : Tree 12 := .close 8 0x715475a3738271825321524183213210
private theorem box29715_11_gram12_checked : box29715_11_gram12.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box29715_11_gram12_run (by decide +kernel)

def box29715_11_gram10 : Tree 12 := .split 2 0x71828742 1 2 (40557641375585) box29715_11_gram11 box29715_11_gram12
private theorem box29715_11_gram10_checked : box29715_11_gram10.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box29715_11_gram10_run box29715_11_gram10_left_eq box29715_11_gram10_right_eq box29715_11_gram11_checked box29715_11_gram12_checked

private def box29715_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram9_right.bind (run row29715Orientation.signs 32 0x52b6b26581747182b891b281b82152b6b2658174b28152b67182b891b281b26581747182b89152b681747182b291928181747182b26581747182874281425241))).map Grid.toRows)
private def box29715_11_gram13_run0 : Option (Grid 12) := box29715_11_gram13_run0Rows.map Grid.ofRows
private theorem box29715_11_gram13_run0_eq : (box29715_11_gram9_right.bind (run row29715Orientation.signs 32 0x52b6b26581747182b891b281b82152b6b2658174b28152b67182b891b281b26581747182b89152b681747182b291928181747182b26581747182874281425241)) = box29715_11_gram13_run0 := by decide +kernel

private theorem box29715_11_gram13_run : box29715_11_gram9_right.bind (run row29715Orientation.signs 32 0x52b6b26581747182b891b281b82152b6b2658174b28152b67182b891b281b26581747182b89152b681747182b291928181747182b26581747182874281425241) = box29715_11_gram13_run0 :=
  box29715_11_gram13_run0_eq

private def box29715_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram13_run0 0 0 1 2 (40557641375585) false).map Grid.toRows)
private def box29715_11_gram13_left : Option (Grid 12) := box29715_11_gram13_leftRows.map Grid.ofRows
private theorem box29715_11_gram13_left_eq : splitChild? row29715Orientation.signs box29715_11_gram13_run0 0 0 1 2 (40557641375585) false = box29715_11_gram13_left := by decide +kernel

private def box29715_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram13_run0 0 0 1 2 (40557641375585) true).map Grid.toRows)
private def box29715_11_gram13_right : Option (Grid 12) := box29715_11_gram13_rightRows.map Grid.ofRows
private theorem box29715_11_gram13_right_eq : splitChild? row29715Orientation.signs box29715_11_gram13_run0 0 0 1 2 (40557641375585) true = box29715_11_gram13_right := by decide +kernel

private def box29715_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram13_left.bind (run row29715Orientation.signs 4 0xb562b2815241b821))).map Grid.toRows)
private def box29715_11_gram14_run0 : Option (Grid 12) := box29715_11_gram14_run0Rows.map Grid.ofRows
private theorem box29715_11_gram14_run0_eq : (box29715_11_gram13_left.bind (run row29715Orientation.signs 4 0xb562b2815241b821)) = box29715_11_gram14_run0 := by decide +kernel

private theorem box29715_11_gram14_run : box29715_11_gram13_left.bind (run row29715Orientation.signs 4 0xb562b2815241b821) = box29715_11_gram14_run0 :=
  box29715_11_gram14_run0_eq

def box29715_11_gram14 : Tree 12 := .close 4 0xb562b2815241b821
private theorem box29715_11_gram14_checked : box29715_11_gram14.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box29715_11_gram14_run (by decide +kernel)

private def box29715_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram13_right.bind (run row29715Orientation.signs 8 0x21b9b265b16561926152913252413210))).map Grid.toRows)
private def box29715_11_gram15_run0 : Option (Grid 12) := box29715_11_gram15_run0Rows.map Grid.ofRows
private theorem box29715_11_gram15_run0_eq : (box29715_11_gram13_right.bind (run row29715Orientation.signs 8 0x21b9b265b16561926152913252413210)) = box29715_11_gram15_run0 := by decide +kernel

private theorem box29715_11_gram15_run : box29715_11_gram13_right.bind (run row29715Orientation.signs 8 0x21b9b265b16561926152913252413210) = box29715_11_gram15_run0 :=
  box29715_11_gram15_run0_eq

def box29715_11_gram15 : Tree 12 := .close 8 0x21b9b265b16561926152913252413210
private theorem box29715_11_gram15_checked : box29715_11_gram15.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box29715_11_gram15_run (by decide +kernel)

def box29715_11_gram13 : Tree 12 := .split 32 0x52b6b26581747182b891b281b82152b6b2658174b28152b67182b891b281b26581747182b89152b681747182b291928181747182b26581747182874281425241 1 2 (40557641375585) box29715_11_gram14 box29715_11_gram15
private theorem box29715_11_gram13_checked : box29715_11_gram13.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box29715_11_gram13_run box29715_11_gram13_left_eq box29715_11_gram13_right_eq box29715_11_gram14_checked box29715_11_gram15_checked

def box29715_11_gram9 : Tree 12 := .split 0 0x0 2 4 (-122978992189515) box29715_11_gram10 box29715_11_gram13
private theorem box29715_11_gram9_checked : box29715_11_gram9.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box29715_11_gram9_run box29715_11_gram9_left_eq box29715_11_gram9_right_eq box29715_11_gram10_checked box29715_11_gram13_checked

private def box29715_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram8_right.bind (run row29715Orientation.signs 11 0x73827082873280748032837273a55321524183213210))).map Grid.toRows)
private def box29715_11_gram16_run0 : Option (Grid 12) := box29715_11_gram16_run0Rows.map Grid.ofRows
private theorem box29715_11_gram16_run0_eq : (box29715_11_gram8_right.bind (run row29715Orientation.signs 11 0x73827082873280748032837273a55321524183213210)) = box29715_11_gram16_run0 := by decide +kernel

private theorem box29715_11_gram16_run : box29715_11_gram8_right.bind (run row29715Orientation.signs 11 0x73827082873280748032837273a55321524183213210) = box29715_11_gram16_run0 :=
  box29715_11_gram16_run0_eq

private def box29715_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram16_run0 0 0 2 4 (-122978992189515) false).map Grid.toRows)
private def box29715_11_gram16_left : Option (Grid 12) := box29715_11_gram16_leftRows.map Grid.ofRows
private theorem box29715_11_gram16_left_eq : splitChild? row29715Orientation.signs box29715_11_gram16_run0 0 0 2 4 (-122978992189515) false = box29715_11_gram16_left := by decide +kernel

private def box29715_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram16_run0 0 0 2 4 (-122978992189515) true).map Grid.toRows)
private def box29715_11_gram16_right : Option (Grid 12) := box29715_11_gram16_rightRows.map Grid.ofRows
private theorem box29715_11_gram16_right_eq : splitChild? row29715Orientation.signs box29715_11_gram16_run0 0 0 2 4 (-122978992189515) true = box29715_11_gram16_right := by decide +kernel

private def box29715_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram16_left.bind (run row29715Orientation.signs 5 0x43828372437287424321))).map Grid.toRows)
private def box29715_11_gram17_run0 : Option (Grid 12) := box29715_11_gram17_run0Rows.map Grid.ofRows
private theorem box29715_11_gram17_run0_eq : (box29715_11_gram16_left.bind (run row29715Orientation.signs 5 0x43828372437287424321)) = box29715_11_gram17_run0 := by decide +kernel

private theorem box29715_11_gram17_run : box29715_11_gram16_left.bind (run row29715Orientation.signs 5 0x43828372437287424321) = box29715_11_gram17_run0 :=
  box29715_11_gram17_run0_eq

def box29715_11_gram17 : Tree 12 := .close 5 0x43828372437287424321
private theorem box29715_11_gram17_checked : box29715_11_gram17.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box29715_11_gram17_run (by decide +kernel)

private def box29715_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram16_right.bind (run row29715Orientation.signs 6 0x7421715475a3738287427130))).map Grid.toRows)
private def box29715_11_gram18_run0 : Option (Grid 12) := box29715_11_gram18_run0Rows.map Grid.ofRows
private theorem box29715_11_gram18_run0_eq : (box29715_11_gram16_right.bind (run row29715Orientation.signs 6 0x7421715475a3738287427130)) = box29715_11_gram18_run0 := by decide +kernel

private theorem box29715_11_gram18_run : box29715_11_gram16_right.bind (run row29715Orientation.signs 6 0x7421715475a3738287427130) = box29715_11_gram18_run0 :=
  box29715_11_gram18_run0_eq

def box29715_11_gram18 : Tree 12 := .close 6 0x7421715475a3738287427130
private theorem box29715_11_gram18_checked : box29715_11_gram18.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box29715_11_gram18_run (by decide +kernel)

def box29715_11_gram16 : Tree 12 := .split 11 0x73827082873280748032837273a55321524183213210 2 4 (-122978992189515) box29715_11_gram17 box29715_11_gram18
private theorem box29715_11_gram16_checked : box29715_11_gram16.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box29715_11_gram16_run box29715_11_gram16_left_eq box29715_11_gram16_right_eq box29715_11_gram17_checked box29715_11_gram18_checked

def box29715_11_gram8 : Tree 12 := .split 1 0x8742 1 2 (54527121266712) box29715_11_gram9 box29715_11_gram16
private theorem box29715_11_gram8_checked : box29715_11_gram8.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box29715_11_gram8_run box29715_11_gram8_left_eq box29715_11_gram8_right_eq box29715_11_gram9_checked box29715_11_gram16_checked

def box29715_11_gram2 : Tree 12 := .split 1 0x4251 2 4 (-137635575664422) box29715_11_gram3 box29715_11_gram8
private theorem box29715_11_gram2_checked : box29715_11_gram2.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box29715_11_gram2_run box29715_11_gram2_left_eq box29715_11_gram2_right_eq box29715_11_gram3_checked box29715_11_gram8_checked

private def box29715_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram1_right.bind (run row29715Orientation.signs 19 0x873283212130321032a773a5a2757584a2537382874285324251534152418321432121303210))).map Grid.toRows)
private def box29715_11_gram19_run0 : Option (Grid 12) := box29715_11_gram19_run0Rows.map Grid.ofRows
private theorem box29715_11_gram19_run0_eq : (box29715_11_gram1_right.bind (run row29715Orientation.signs 19 0x873283212130321032a773a5a2757584a2537382874285324251534152418321432121303210)) = box29715_11_gram19_run0 := by decide +kernel

private theorem box29715_11_gram19_run : box29715_11_gram1_right.bind (run row29715Orientation.signs 19 0x873283212130321032a773a5a2757584a2537382874285324251534152418321432121303210) = box29715_11_gram19_run0 :=
  box29715_11_gram19_run0_eq

def box29715_11_gram19 : Tree 12 := .close 19 0x873283212130321032a773a5a2757584a2537382874285324251534152418321432121303210
private theorem box29715_11_gram19_checked : box29715_11_gram19.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box29715_11_gram19_run (by decide +kernel)

def box29715_11_gram1 : Tree 12 := .split 1 0x2140 1 2 (82466081048966) box29715_11_gram2 box29715_11_gram19
private theorem box29715_11_gram1_checked : box29715_11_gram1.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box29715_11_gram1_run box29715_11_gram1_left_eq box29715_11_gram1_right_eq box29715_11_gram2_checked box29715_11_gram19_checked

private def box29715_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram0_right.bind (run row29715Orientation.signs 1 0x8742))).map Grid.toRows)
private def box29715_11_gram20_run0 : Option (Grid 12) := box29715_11_gram20_run0Rows.map Grid.ofRows
private theorem box29715_11_gram20_run0_eq : (box29715_11_gram0_right.bind (run row29715Orientation.signs 1 0x8742)) = box29715_11_gram20_run0 := by decide +kernel

private theorem box29715_11_gram20_run : box29715_11_gram0_right.bind (run row29715Orientation.signs 1 0x8742) = box29715_11_gram20_run0 :=
  box29715_11_gram20_run0_eq

private def box29715_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram20_run0 0 0 1 2 (90789704607014) false).map Grid.toRows)
private def box29715_11_gram20_left : Option (Grid 12) := box29715_11_gram20_leftRows.map Grid.ofRows
private theorem box29715_11_gram20_left_eq : splitChild? row29715Orientation.signs box29715_11_gram20_run0 0 0 1 2 (90789704607014) false = box29715_11_gram20_left := by decide +kernel

private def box29715_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram20_run0 0 0 1 2 (90789704607014) true).map Grid.toRows)
private def box29715_11_gram20_right : Option (Grid 12) := box29715_11_gram20_rightRows.map Grid.ofRows
private theorem box29715_11_gram20_right_eq : splitChild? row29715Orientation.signs box29715_11_gram20_run0 0 0 1 2 (90789704607014) true = box29715_11_gram20_right := by decide +kernel

private theorem box29715_11_gram21_run : box29715_11_gram20_left.bind (run row29715Orientation.signs 0 0x0) = box29715_11_gram20_left :=
  run_from_zero row29715Orientation.signs 0 box29715_11_gram20_left

private def box29715_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram20_left 0 0 2 4 (-67455285099533) false).map Grid.toRows)
private def box29715_11_gram21_left : Option (Grid 12) := box29715_11_gram21_leftRows.map Grid.ofRows
private theorem box29715_11_gram21_left_eq : splitChild? row29715Orientation.signs box29715_11_gram20_left 0 0 2 4 (-67455285099533) false = box29715_11_gram21_left := by decide +kernel

private def box29715_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram20_left 0 0 2 4 (-67455285099533) true).map Grid.toRows)
private def box29715_11_gram21_right : Option (Grid 12) := box29715_11_gram21_rightRows.map Grid.ofRows
private theorem box29715_11_gram21_right_eq : splitChild? row29715Orientation.signs box29715_11_gram20_left 0 0 2 4 (-67455285099533) true = box29715_11_gram21_right := by decide +kernel

private def box29715_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram21_left.bind (run row29715Orientation.signs 1 0x8742))).map Grid.toRows)
private def box29715_11_gram22_run0 : Option (Grid 12) := box29715_11_gram22_run0Rows.map Grid.ofRows
private theorem box29715_11_gram22_run0_eq : (box29715_11_gram21_left.bind (run row29715Orientation.signs 1 0x8742)) = box29715_11_gram22_run0 := by decide +kernel

private theorem box29715_11_gram22_run : box29715_11_gram21_left.bind (run row29715Orientation.signs 1 0x8742) = box29715_11_gram22_run0 :=
  box29715_11_gram22_run0_eq

private def box29715_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram22_run0 0 0 1 2 (58688933045736) false).map Grid.toRows)
private def box29715_11_gram22_left : Option (Grid 12) := box29715_11_gram22_leftRows.map Grid.ofRows
private theorem box29715_11_gram22_left_eq : splitChild? row29715Orientation.signs box29715_11_gram22_run0 0 0 1 2 (58688933045736) false = box29715_11_gram22_left := by decide +kernel

private def box29715_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram22_run0 0 0 1 2 (58688933045736) true).map Grid.toRows)
private def box29715_11_gram22_right : Option (Grid 12) := box29715_11_gram22_rightRows.map Grid.ofRows
private theorem box29715_11_gram22_right_eq : splitChild? row29715Orientation.signs box29715_11_gram22_run0 0 0 1 2 (58688933045736) true = box29715_11_gram22_right := by decide +kernel

private def box29715_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram22_left.bind (run row29715Orientation.signs 14 0x52b6b26552b6b26552b6b26552b6b26552b6b2657182928152413210))).map Grid.toRows)
private def box29715_11_gram23_run0 : Option (Grid 12) := box29715_11_gram23_run0Rows.map Grid.ofRows
private theorem box29715_11_gram23_run0_eq : (box29715_11_gram22_left.bind (run row29715Orientation.signs 14 0x52b6b26552b6b26552b6b26552b6b26552b6b2657182928152413210)) = box29715_11_gram23_run0 := by decide +kernel

private theorem box29715_11_gram23_run : box29715_11_gram22_left.bind (run row29715Orientation.signs 14 0x52b6b26552b6b26552b6b26552b6b26552b6b2657182928152413210) = box29715_11_gram23_run0 :=
  box29715_11_gram23_run0_eq

private def box29715_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram23_run0 0 0 2 4 (-87888846907071) false).map Grid.toRows)
private def box29715_11_gram23_left : Option (Grid 12) := box29715_11_gram23_leftRows.map Grid.ofRows
private theorem box29715_11_gram23_left_eq : splitChild? row29715Orientation.signs box29715_11_gram23_run0 0 0 2 4 (-87888846907071) false = box29715_11_gram23_left := by decide +kernel

private def box29715_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram23_run0 0 0 2 4 (-87888846907071) true).map Grid.toRows)
private def box29715_11_gram23_right : Option (Grid 12) := box29715_11_gram23_rightRows.map Grid.ofRows
private theorem box29715_11_gram23_right_eq : splitChild? row29715Orientation.signs box29715_11_gram23_run0 0 0 2 4 (-87888846907071) true = box29715_11_gram23_right := by decide +kernel

private def box29715_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram23_left.bind (run row29715Orientation.signs 3 0x817487427142))).map Grid.toRows)
private def box29715_11_gram24_run0 : Option (Grid 12) := box29715_11_gram24_run0Rows.map Grid.ofRows
private theorem box29715_11_gram24_run0_eq : (box29715_11_gram23_left.bind (run row29715Orientation.signs 3 0x817487427142)) = box29715_11_gram24_run0 := by decide +kernel

private theorem box29715_11_gram24_run : box29715_11_gram23_left.bind (run row29715Orientation.signs 3 0x817487427142) = box29715_11_gram24_run0 :=
  box29715_11_gram24_run0_eq

private def box29715_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram24_run0 0 0 1 2 (42638547265097) false).map Grid.toRows)
private def box29715_11_gram24_left : Option (Grid 12) := box29715_11_gram24_leftRows.map Grid.ofRows
private theorem box29715_11_gram24_left_eq : splitChild? row29715Orientation.signs box29715_11_gram24_run0 0 0 1 2 (42638547265097) false = box29715_11_gram24_left := by decide +kernel

private def box29715_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram24_run0 0 0 1 2 (42638547265097) true).map Grid.toRows)
private def box29715_11_gram24_right : Option (Grid 12) := box29715_11_gram24_rightRows.map Grid.ofRows
private theorem box29715_11_gram24_right_eq : splitChild? row29715Orientation.signs box29715_11_gram24_run0 0 0 1 2 (42638547265097) true = box29715_11_gram24_right := by decide +kernel

private def box29715_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram24_left.bind (run row29715Orientation.signs 8 0x21b9b265b15252b6b265b29192815241))).map Grid.toRows)
private def box29715_11_gram25_run0 : Option (Grid 12) := box29715_11_gram25_run0Rows.map Grid.ofRows
private theorem box29715_11_gram25_run0_eq : (box29715_11_gram24_left.bind (run row29715Orientation.signs 8 0x21b9b265b15252b6b265b29192815241)) = box29715_11_gram25_run0 := by decide +kernel

private theorem box29715_11_gram25_run : box29715_11_gram24_left.bind (run row29715Orientation.signs 8 0x21b9b265b15252b6b265b29192815241) = box29715_11_gram25_run0 :=
  box29715_11_gram25_run0_eq

def box29715_11_gram25 : Tree 12 := .close 8 0x21b9b265b15252b6b265b29192815241
private theorem box29715_11_gram25_checked : box29715_11_gram25.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box29715_11_gram25_run (by decide +kernel)

private def box29715_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram24_right.bind (run row29715Orientation.signs 25 0xb1626152b291928152b6b265b165817471b26192b15261529132b291928152b6913292b1b2919281b2658174714252413210))).map Grid.toRows)
private def box29715_11_gram26_run0 : Option (Grid 12) := box29715_11_gram26_run0Rows.map Grid.ofRows
private theorem box29715_11_gram26_run0_eq : (box29715_11_gram24_right.bind (run row29715Orientation.signs 25 0xb1626152b291928152b6b265b165817471b26192b15261529132b291928152b6913292b1b2919281b2658174714252413210)) = box29715_11_gram26_run0 := by decide +kernel

private theorem box29715_11_gram26_run : box29715_11_gram24_right.bind (run row29715Orientation.signs 25 0xb1626152b291928152b6b265b165817471b26192b15261529132b291928152b6913292b1b2919281b2658174714252413210) = box29715_11_gram26_run0 :=
  box29715_11_gram26_run0_eq

def box29715_11_gram26 : Tree 12 := .close 25 0xb1626152b291928152b6b265b165817471b26192b15261529132b291928152b6913292b1b2919281b2658174714252413210
private theorem box29715_11_gram26_checked : box29715_11_gram26.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box29715_11_gram26_run (by decide +kernel)

def box29715_11_gram24 : Tree 12 := .split 3 0x817487427142 1 2 (42638547265097) box29715_11_gram25 box29715_11_gram26
private theorem box29715_11_gram24_checked : box29715_11_gram24.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box29715_11_gram24_run box29715_11_gram24_left_eq box29715_11_gram24_right_eq box29715_11_gram25_checked box29715_11_gram26_checked

private def box29715_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram23_right.bind (run row29715Orientation.signs 32 0x9243439294629281328194614361926132619631962163ba83b96198918664b5817471b2b392b1928672b472b1527642614292b19281b821b421b321a640634063ba32b9a4b652b664b5b26576848174a6b271b2b472b152604292b19281b421b321324052b664b5b265817471b2b472b421432152b6a275b26561527142439152419421))).map Grid.toRows)
private def box29715_11_gram27_run0 : Option (Grid 12) := box29715_11_gram27_run0Rows.map Grid.ofRows
private theorem box29715_11_gram27_run0_eq : (box29715_11_gram23_right.bind (run row29715Orientation.signs 32 0x9243439294629281328194614361926132619631962163ba83b96198918664b5817471b2b392b1928672b472b1527642614292b19281b821b421b321a640634063ba32b9a4b652b664b5b26576848174a6b271b2b472b152604292b19281b421b321324052b664b5b265817471b2b472b421432152b6a275b26561527142439152419421)) = box29715_11_gram27_run0 := by decide +kernel

private def box29715_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram27_run0.bind (run row29715Orientation.signs 32 0x9243439294629281328194614361926132619631962163ba83b96198918664b5817471b2b392b1928672b472b1527642614292b19281b821b421b321a640634063ba32b9))).map Grid.toRows)
private def box29715_11_gram27_run32 : Option (Grid 12) := box29715_11_gram27_run32Rows.map Grid.ofRows
private theorem box29715_11_gram27_run32_eq : (box29715_11_gram27_run0.bind (run row29715Orientation.signs 32 0x9243439294629281328194614361926132619631962163ba83b96198918664b5817471b2b392b1928672b472b1527642614292b19281b821b421b321a640634063ba32b9)) = box29715_11_gram27_run32 := by decide +kernel

private def box29715_11_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram27_run32.bind (run row29715Orientation.signs 2 0x92434392))).map Grid.toRows)
private def box29715_11_gram27_run64 : Option (Grid 12) := box29715_11_gram27_run64Rows.map Grid.ofRows
private theorem box29715_11_gram27_run64_eq : (box29715_11_gram27_run32.bind (run row29715Orientation.signs 2 0x92434392)) = box29715_11_gram27_run64 := by decide +kernel

private theorem box29715_11_gram27_run : box29715_11_gram23_right.bind (run row29715Orientation.signs 66 0x9243439294629281328194614361926132619631962163ba83b96198918664b5817471b2b392b1928672b472b1527642614292b19281b821b421b321a640634063ba32b9a4b652b664b5b26576848174a6b271b2b472b152604292b19281b421b321324052b664b5b265817471b2b472b421432152b6a275b26561527142439152419421) = box29715_11_gram27_run64 :=
  run_from_eq row29715Orientation.signs 32 34 0x9243439294629281328194614361926132619631962163ba83b96198918664b5817471b2b392b1928672b472b1527642614292b19281b821b421b321a640634063ba32b9a4b652b664b5b26576848174a6b271b2b472b152604292b19281b421b321324052b664b5b265817471b2b472b421432152b6a275b26561527142439152419421 box29715_11_gram27_run0_eq (run_from_eq row29715Orientation.signs 32 2 0x9243439294629281328194614361926132619631962163ba83b96198918664b5817471b2b392b1928672b472b1527642614292b19281b821b421b321a640634063ba32b9 box29715_11_gram27_run32_eq (box29715_11_gram27_run64_eq))

def box29715_11_gram27 : Tree 12 := .close 66 0x9243439294629281328194614361926132619631962163ba83b96198918664b5817471b2b392b1928672b472b1527642614292b19281b821b421b321a640634063ba32b9a4b652b664b5b26576848174a6b271b2b472b152604292b19281b421b321324052b664b5b265817471b2b472b421432152b6a275b26561527142439152419421
private theorem box29715_11_gram27_checked : box29715_11_gram27.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box29715_11_gram27_run (by decide +kernel)

def box29715_11_gram23 : Tree 12 := .split 14 0x52b6b26552b6b26552b6b26552b6b26552b6b2657182928152413210 2 4 (-87888846907071) box29715_11_gram24 box29715_11_gram27
private theorem box29715_11_gram23_checked : box29715_11_gram23.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box29715_11_gram23_run box29715_11_gram23_left_eq box29715_11_gram23_right_eq box29715_11_gram24_checked box29715_11_gram27_checked

private def box29715_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram22_right.bind (run row29715Orientation.signs 1 0x3210))).map Grid.toRows)
private def box29715_11_gram28_run0 : Option (Grid 12) := box29715_11_gram28_run0Rows.map Grid.ofRows
private theorem box29715_11_gram28_run0_eq : (box29715_11_gram22_right.bind (run row29715Orientation.signs 1 0x3210)) = box29715_11_gram28_run0 := by decide +kernel

private theorem box29715_11_gram28_run : box29715_11_gram22_right.bind (run row29715Orientation.signs 1 0x3210) = box29715_11_gram28_run0 :=
  box29715_11_gram28_run0_eq

private def box29715_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram28_run0 0 0 2 4 (-87888846907071) false).map Grid.toRows)
private def box29715_11_gram28_left : Option (Grid 12) := box29715_11_gram28_leftRows.map Grid.ofRows
private theorem box29715_11_gram28_left_eq : splitChild? row29715Orientation.signs box29715_11_gram28_run0 0 0 2 4 (-87888846907071) false = box29715_11_gram28_left := by decide +kernel

private def box29715_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram28_run0 0 0 2 4 (-87888846907071) true).map Grid.toRows)
private def box29715_11_gram28_right : Option (Grid 12) := box29715_11_gram28_rightRows.map Grid.ofRows
private theorem box29715_11_gram28_right_eq : splitChild? row29715Orientation.signs box29715_11_gram28_run0 0 0 2 4 (-87888846907071) true = box29715_11_gram28_right := by decide +kernel

private def box29715_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram28_left.bind (run row29715Orientation.signs 5 0x73a55321438287425241))).map Grid.toRows)
private def box29715_11_gram29_run0 : Option (Grid 12) := box29715_11_gram29_run0Rows.map Grid.ofRows
private theorem box29715_11_gram29_run0_eq : (box29715_11_gram28_left.bind (run row29715Orientation.signs 5 0x73a55321438287425241)) = box29715_11_gram29_run0 := by decide +kernel

private theorem box29715_11_gram29_run : box29715_11_gram28_left.bind (run row29715Orientation.signs 5 0x73a55321438287425241) = box29715_11_gram29_run0 :=
  box29715_11_gram29_run0_eq

private def box29715_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram29_run0 0 0 1 2 (74739318826375) false).map Grid.toRows)
private def box29715_11_gram29_left : Option (Grid 12) := box29715_11_gram29_leftRows.map Grid.ofRows
private theorem box29715_11_gram29_left_eq : splitChild? row29715Orientation.signs box29715_11_gram29_run0 0 0 1 2 (74739318826375) false = box29715_11_gram29_left := by decide +kernel

private def box29715_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram29_run0 0 0 1 2 (74739318826375) true).map Grid.toRows)
private def box29715_11_gram29_right : Option (Grid 12) := box29715_11_gram29_rightRows.map Grid.ofRows
private theorem box29715_11_gram29_right_eq : splitChild? row29715Orientation.signs box29715_11_gram29_run0 0 0 1 2 (74739318826375) true = box29715_11_gram29_right := by decide +kernel

private def box29715_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram29_left.bind (run row29715Orientation.signs 14 0x437273a57543437273a575437382437273a583215321524143213210))).map Grid.toRows)
private def box29715_11_gram30_run0 : Option (Grid 12) := box29715_11_gram30_run0Rows.map Grid.ofRows
private theorem box29715_11_gram30_run0_eq : (box29715_11_gram29_left.bind (run row29715Orientation.signs 14 0x437273a57543437273a575437382437273a583215321524143213210)) = box29715_11_gram30_run0 := by decide +kernel

private theorem box29715_11_gram30_run : box29715_11_gram29_left.bind (run row29715Orientation.signs 14 0x437273a57543437273a575437382437273a583215321524143213210) = box29715_11_gram30_run0 :=
  box29715_11_gram30_run0_eq

def box29715_11_gram30 : Tree 12 := .close 14 0x437273a57543437273a575437382437273a583215321524143213210
private theorem box29715_11_gram30_checked : box29715_11_gram30.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box29715_11_gram30_run (by decide +kernel)

private def box29715_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram29_right.bind (run row29715Orientation.signs 11 0x5321537475a373824372734252418321532143213210))).map Grid.toRows)
private def box29715_11_gram31_run0 : Option (Grid 12) := box29715_11_gram31_run0Rows.map Grid.ofRows
private theorem box29715_11_gram31_run0_eq : (box29715_11_gram29_right.bind (run row29715Orientation.signs 11 0x5321537475a373824372734252418321532143213210)) = box29715_11_gram31_run0 := by decide +kernel

private theorem box29715_11_gram31_run : box29715_11_gram29_right.bind (run row29715Orientation.signs 11 0x5321537475a373824372734252418321532143213210) = box29715_11_gram31_run0 :=
  box29715_11_gram31_run0_eq

def box29715_11_gram31 : Tree 12 := .close 11 0x5321537475a373824372734252418321532143213210
private theorem box29715_11_gram31_checked : box29715_11_gram31.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram29_right = true :=
  Tree.checkToFrom_close_eq box29715_11_gram31_run (by decide +kernel)

def box29715_11_gram29 : Tree 12 := .split 5 0x73a55321438287425241 1 2 (74739318826375) box29715_11_gram30 box29715_11_gram31
private theorem box29715_11_gram29_checked : box29715_11_gram29.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box29715_11_gram29_run box29715_11_gram29_left_eq box29715_11_gram29_right_eq box29715_11_gram30_checked box29715_11_gram31_checked

private def box29715_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram28_right.bind (run row29715Orientation.signs 6 0x52b6b26552b6b26587425241))).map Grid.toRows)
private def box29715_11_gram32_run0 : Option (Grid 12) := box29715_11_gram32_run0Rows.map Grid.ofRows
private theorem box29715_11_gram32_run0_eq : (box29715_11_gram28_right.bind (run row29715Orientation.signs 6 0x52b6b26552b6b26587425241)) = box29715_11_gram32_run0 := by decide +kernel

private theorem box29715_11_gram32_run : box29715_11_gram28_right.bind (run row29715Orientation.signs 6 0x52b6b26552b6b26587425241) = box29715_11_gram32_run0 :=
  box29715_11_gram32_run0_eq

private def box29715_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram32_run0 0 0 1 2 (74739318826375) false).map Grid.toRows)
private def box29715_11_gram32_left : Option (Grid 12) := box29715_11_gram32_leftRows.map Grid.ofRows
private theorem box29715_11_gram32_left_eq : splitChild? row29715Orientation.signs box29715_11_gram32_run0 0 0 1 2 (74739318826375) false = box29715_11_gram32_left := by decide +kernel

private def box29715_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_11_gram32_run0 0 0 1 2 (74739318826375) true).map Grid.toRows)
private def box29715_11_gram32_right : Option (Grid 12) := box29715_11_gram32_rightRows.map Grid.ofRows
private theorem box29715_11_gram32_right_eq : splitChild? row29715Orientation.signs box29715_11_gram32_run0 0 0 1 2 (74739318826375) true = box29715_11_gram32_right := by decide +kernel

private def box29715_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram32_left.bind (run row29715Orientation.signs 16 0xb253b392b2919281b321532152b6b265817471b2b152714252b6b26571825241))).map Grid.toRows)
private def box29715_11_gram33_run0 : Option (Grid 12) := box29715_11_gram33_run0Rows.map Grid.ofRows
private theorem box29715_11_gram33_run0_eq : (box29715_11_gram32_left.bind (run row29715Orientation.signs 16 0xb253b392b2919281b321532152b6b265817471b2b152714252b6b26571825241)) = box29715_11_gram33_run0 := by decide +kernel

private theorem box29715_11_gram33_run : box29715_11_gram32_left.bind (run row29715Orientation.signs 16 0xb253b392b2919281b321532152b6b265817471b2b152714252b6b26571825241) = box29715_11_gram33_run0 :=
  box29715_11_gram33_run0_eq

def box29715_11_gram33 : Tree 12 := .close 16 0xb253b392b2919281b321532152b6b265817471b2b152714252b6b26571825241
private theorem box29715_11_gram33_checked : box29715_11_gram33.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box29715_11_gram33_run (by decide +kernel)

private def box29715_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram32_right.bind (run row29715Orientation.signs 13 0x2174715475a37132532152b673a5b26573825241832153213210))).map Grid.toRows)
private def box29715_11_gram34_run0 : Option (Grid 12) := box29715_11_gram34_run0Rows.map Grid.ofRows
private theorem box29715_11_gram34_run0_eq : (box29715_11_gram32_right.bind (run row29715Orientation.signs 13 0x2174715475a37132532152b673a5b26573825241832153213210)) = box29715_11_gram34_run0 := by decide +kernel

private theorem box29715_11_gram34_run : box29715_11_gram32_right.bind (run row29715Orientation.signs 13 0x2174715475a37132532152b673a5b26573825241832153213210) = box29715_11_gram34_run0 :=
  box29715_11_gram34_run0_eq

def box29715_11_gram34 : Tree 12 := .close 13 0x2174715475a37132532152b673a5b26573825241832153213210
private theorem box29715_11_gram34_checked : box29715_11_gram34.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box29715_11_gram34_run (by decide +kernel)

def box29715_11_gram32 : Tree 12 := .split 6 0x52b6b26552b6b26587425241 1 2 (74739318826375) box29715_11_gram33 box29715_11_gram34
private theorem box29715_11_gram32_checked : box29715_11_gram32.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram28_right = true :=
  Tree.checkToFrom_split_eq box29715_11_gram32_run box29715_11_gram32_left_eq box29715_11_gram32_right_eq box29715_11_gram33_checked box29715_11_gram34_checked

def box29715_11_gram28 : Tree 12 := .split 1 0x3210 2 4 (-87888846907071) box29715_11_gram29 box29715_11_gram32
private theorem box29715_11_gram28_checked : box29715_11_gram28.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box29715_11_gram28_run box29715_11_gram28_left_eq box29715_11_gram28_right_eq box29715_11_gram29_checked box29715_11_gram32_checked

def box29715_11_gram22 : Tree 12 := .split 1 0x8742 1 2 (58688933045736) box29715_11_gram23 box29715_11_gram28
private theorem box29715_11_gram22_checked : box29715_11_gram22.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box29715_11_gram22_run box29715_11_gram22_left_eq box29715_11_gram22_right_eq box29715_11_gram23_checked box29715_11_gram28_checked

private def box29715_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram21_right.bind (run row29715Orientation.signs 2 0x42878742))).map Grid.toRows)
private def box29715_11_gram35_run0 : Option (Grid 12) := box29715_11_gram35_run0Rows.map Grid.ofRows
private theorem box29715_11_gram35_run0_eq : (box29715_11_gram21_right.bind (run row29715Orientation.signs 2 0x42878742)) = box29715_11_gram35_run0 := by decide +kernel

private theorem box29715_11_gram35_run : box29715_11_gram21_right.bind (run row29715Orientation.signs 2 0x42878742) = box29715_11_gram35_run0 :=
  box29715_11_gram35_run0_eq

def box29715_11_gram35 : Tree 12 := .close 2 0x42878742
private theorem box29715_11_gram35_checked : box29715_11_gram35.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box29715_11_gram35_run (by decide +kernel)

def box29715_11_gram21 : Tree 12 := .split 0 0x0 2 4 (-67455285099533) box29715_11_gram22 box29715_11_gram35
private theorem box29715_11_gram21_checked : box29715_11_gram21.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box29715_11_gram21_run box29715_11_gram21_left_eq box29715_11_gram21_right_eq box29715_11_gram22_checked box29715_11_gram35_checked

private def box29715_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram20_right.bind (run row29715Orientation.signs 32 0x5174715475a373827132832153212130321052b673a5b29373829281b321832153212130321052b6b293913292819231b32121303210b293913292819231b321213032109132923121303210928121303210))).map Grid.toRows)
private def box29715_11_gram36_run0 : Option (Grid 12) := box29715_11_gram36_run0Rows.map Grid.ofRows
private theorem box29715_11_gram36_run0_eq : (box29715_11_gram20_right.bind (run row29715Orientation.signs 32 0x5174715475a373827132832153212130321052b673a5b29373829281b321832153212130321052b6b293913292819231b32121303210b293913292819231b321213032109132923121303210928121303210)) = box29715_11_gram36_run0 := by decide +kernel

private def box29715_11_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_11_gram36_run0.bind (run row29715Orientation.signs 9 0x5174715475a3738271328321532121303210))).map Grid.toRows)
private def box29715_11_gram36_run32 : Option (Grid 12) := box29715_11_gram36_run32Rows.map Grid.ofRows
private theorem box29715_11_gram36_run32_eq : (box29715_11_gram36_run0.bind (run row29715Orientation.signs 9 0x5174715475a3738271328321532121303210)) = box29715_11_gram36_run32 := by decide +kernel

private theorem box29715_11_gram36_run : box29715_11_gram20_right.bind (run row29715Orientation.signs 41 0x5174715475a373827132832153212130321052b673a5b29373829281b321832153212130321052b6b293913292819231b32121303210b293913292819231b321213032109132923121303210928121303210) = box29715_11_gram36_run32 :=
  run_from_eq row29715Orientation.signs 32 9 0x5174715475a373827132832153212130321052b673a5b29373829281b321832153212130321052b6b293913292819231b32121303210b293913292819231b321213032109132923121303210928121303210 box29715_11_gram36_run0_eq (box29715_11_gram36_run32_eq)

def box29715_11_gram36 : Tree 12 := .close 41 0x5174715475a373827132832153212130321052b673a5b29373829281b321832153212130321052b6b293913292819231b32121303210b293913292819231b321213032109132923121303210928121303210
private theorem box29715_11_gram36_checked : box29715_11_gram36.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box29715_11_gram36_run (by decide +kernel)

def box29715_11_gram20 : Tree 12 := .split 1 0x8742 1 2 (90789704607014) box29715_11_gram21 box29715_11_gram36
private theorem box29715_11_gram20_checked : box29715_11_gram20.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box29715_11_gram20_run box29715_11_gram20_left_eq box29715_11_gram20_right_eq box29715_11_gram21_checked box29715_11_gram36_checked

def box29715_11_gram0 : Tree 12 := .split 4 0x4391213032109486 2 4 (-108322408714608) box29715_11_gram1 box29715_11_gram20
private theorem box29715_11_gram0_checked : box29715_11_gram0.checkToFrom row29715Orientation.signs (fun _ => false) box29715_11_start = true :=
  Tree.checkToFrom_split_eq box29715_11_gram0_run box29715_11_gram0_left_eq box29715_11_gram0_right_eq box29715_11_gram1_checked box29715_11_gram20_checked

def box29715_11 : CoherenceTree 12 := .box box29715_11_gram0

theorem box29715_11_checked : box29715_11.withAngles row29715Pattern row29715Orientation.signs row29715Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29715Pattern) (s := row29715Orientation.signs) (cuts := row29715Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box29715_11_gram0)
    box29715_11_start_eq box29715_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
