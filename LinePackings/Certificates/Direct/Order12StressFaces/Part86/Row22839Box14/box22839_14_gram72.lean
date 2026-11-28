module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box14.Bounds

/-! # Gram checks for row 22839 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box22839_14_gram72_run : box22839_14_gram60_right.bind (run row22839Orientation.signs 0 0x0) = box22839_14_gram60_right :=
  run_from_zero row22839Orientation.signs 0 box22839_14_gram60_right

private def box22839_14_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram60_right 0 0 0 5 (201780181939121) false).map Grid.toRows)
private def box22839_14_gram72_left : Option (Grid 12) := box22839_14_gram72_leftRows.map Grid.ofRows
private theorem box22839_14_gram72_left_eq : splitChild? row22839Orientation.signs box22839_14_gram60_right 0 0 0 5 (201780181939121) false = box22839_14_gram72_left := by decide +kernel

private def box22839_14_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram60_right 0 0 0 5 (201780181939121) true).map Grid.toRows)
private def box22839_14_gram72_right : Option (Grid 12) := box22839_14_gram72_rightRows.map Grid.ofRows
private theorem box22839_14_gram72_right_eq : splitChild? row22839Orientation.signs box22839_14_gram60_right 0 0 0 5 (201780181939121) true = box22839_14_gram72_right := by decide +kernel

private def box22839_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram72_left.bind (run row22839Orientation.signs 31 0xb354b052b460b9a6b295b043a6409240b354a0547532649042503210a587a7439543a0439043605275327351435180514051853132502150954065405310))).map Grid.toRows)
private def box22839_14_gram73_run0 : Option (Grid 12) := box22839_14_gram73_run0Rows.map Grid.ofRows
private theorem box22839_14_gram73_run0_eq : (box22839_14_gram72_left.bind (run row22839Orientation.signs 31 0xb354b052b460b9a6b295b043a6409240b354a0547532649042503210a587a7439543a0439043605275327351435180514051853132502150954065405310)) = box22839_14_gram73_run0 := by decide +kernel

private theorem box22839_14_gram73_run : box22839_14_gram72_left.bind (run row22839Orientation.signs 31 0xb354b052b460b9a6b295b043a6409240b354a0547532649042503210a587a7439543a0439043605275327351435180514051853132502150954065405310) = box22839_14_gram73_run0 :=
  box22839_14_gram73_run0_eq

private def box22839_14_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram73_run0 0 0 4 5 (125167176983885) false).map Grid.toRows)
private def box22839_14_gram73_left : Option (Grid 12) := box22839_14_gram73_leftRows.map Grid.ofRows
private theorem box22839_14_gram73_left_eq : splitChild? row22839Orientation.signs box22839_14_gram73_run0 0 0 4 5 (125167176983885) false = box22839_14_gram73_left := by decide +kernel

private def box22839_14_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram73_run0 0 0 4 5 (125167176983885) true).map Grid.toRows)
private def box22839_14_gram73_right : Option (Grid 12) := box22839_14_gram73_rightRows.map Grid.ofRows
private theorem box22839_14_gram73_right_eq : splitChild? row22839Orientation.signs box22839_14_gram73_run0 0 0 4 5 (125167176983885) true = box22839_14_gram73_right := by decide +kernel

private def box22839_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram73_left.bind (run row22839Orientation.signs 32 0x84baa098b89597858574b0549853b4a0b960b46084baa098b895a9748574b05498538053b4a0b960b46084baa098b8959785a9748574b05498538053b4a084baa0b9a098b895b0959785a97485749853b46084bab8959785a7848574b0549853805384bab89585749853b960b46084bab8958574b0549853b46084bab895b09585749853b960b46084bab8958574b054b960b46084bab895b095b054b960b4609754b054985395416490b4609540b0549143b043904343514051))).map Grid.toRows)
private def box22839_14_gram74_run0 : Option (Grid 12) := box22839_14_gram74_run0Rows.map Grid.ofRows
private theorem box22839_14_gram74_run0_eq : (box22839_14_gram73_left.bind (run row22839Orientation.signs 32 0x84baa098b89597858574b0549853b4a0b960b46084baa098b895a9748574b05498538053b4a0b960b46084baa098b8959785a9748574b05498538053b4a084baa0b9a098b895b0959785a97485749853b46084bab8959785a7848574b0549853805384bab89585749853b960b46084bab8958574b0549853b46084bab895b09585749853b960b46084bab8958574b054b960b46084bab895b095b054b960b4609754b054985395416490b4609540b0549143b043904343514051)) = box22839_14_gram74_run0 := by decide +kernel

private def box22839_14_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram74_run0.bind (run row22839Orientation.signs 32 0x84baa098b89597858574b0549853b4a0b960b46084baa098b895a9748574b05498538053b4a0b960b46084baa098b8959785a9748574b05498538053b4a084baa0b9a098b895b0959785a97485749853b46084bab8959785a7848574b0549853805384bab89585749853b960b46084bab8958574b0549853b460))).map Grid.toRows)
private def box22839_14_gram74_run32 : Option (Grid 12) := box22839_14_gram74_run32Rows.map Grid.ofRows
private theorem box22839_14_gram74_run32_eq : (box22839_14_gram74_run0.bind (run row22839Orientation.signs 32 0x84baa098b89597858574b0549853b4a0b960b46084baa098b895a9748574b05498538053b4a0b960b46084baa098b8959785a9748574b05498538053b4a084baa0b9a098b895b0959785a97485749853b46084bab8959785a7848574b0549853805384bab89585749853b960b46084bab8958574b0549853b460)) = box22839_14_gram74_run32 := by decide +kernel

private def box22839_14_gram74_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram74_run32.bind (run row22839Orientation.signs 29 0x84baa098b89597858574b0549853b4a0b960b46084baa098b895a9748574b05498538053b4a0b960b46084baa098b8959785a9748574b0549853))).map Grid.toRows)
private def box22839_14_gram74_run64 : Option (Grid 12) := box22839_14_gram74_run64Rows.map Grid.ofRows
private theorem box22839_14_gram74_run64_eq : (box22839_14_gram74_run32.bind (run row22839Orientation.signs 29 0x84baa098b89597858574b0549853b4a0b960b46084baa098b895a9748574b05498538053b4a0b960b46084baa098b8959785a9748574b0549853)) = box22839_14_gram74_run64 := by decide +kernel

private theorem box22839_14_gram74_run : box22839_14_gram73_left.bind (run row22839Orientation.signs 93 0x84baa098b89597858574b0549853b4a0b960b46084baa098b895a9748574b05498538053b4a0b960b46084baa098b8959785a9748574b05498538053b4a084baa0b9a098b895b0959785a97485749853b46084bab8959785a7848574b0549853805384bab89585749853b960b46084bab8958574b0549853b46084bab895b09585749853b960b46084bab8958574b054b960b46084bab895b095b054b960b4609754b054985395416490b4609540b0549143b043904343514051) = box22839_14_gram74_run64 :=
  run_from_eq row22839Orientation.signs 32 61 0x84baa098b89597858574b0549853b4a0b960b46084baa098b895a9748574b05498538053b4a0b960b46084baa098b8959785a9748574b05498538053b4a084baa0b9a098b895b0959785a97485749853b46084bab8959785a7848574b0549853805384bab89585749853b960b46084bab8958574b0549853b46084bab895b09585749853b960b46084bab8958574b054b960b46084bab895b095b054b960b4609754b054985395416490b4609540b0549143b043904343514051 box22839_14_gram74_run0_eq (run_from_eq row22839Orientation.signs 32 29 0x84baa098b89597858574b0549853b4a0b960b46084baa098b895a9748574b05498538053b4a0b960b46084baa098b8959785a9748574b05498538053b4a084baa0b9a098b895b0959785a97485749853b46084bab8959785a7848574b0549853805384bab89585749853b960b46084bab8958574b0549853b460 box22839_14_gram74_run32_eq (box22839_14_gram74_run64_eq))

private def box22839_14_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram74_run64 0 0 0 5 (198005562037428) false).map Grid.toRows)
private def box22839_14_gram74_left : Option (Grid 12) := box22839_14_gram74_leftRows.map Grid.ofRows
private theorem box22839_14_gram74_left_eq : splitChild? row22839Orientation.signs box22839_14_gram74_run64 0 0 0 5 (198005562037428) false = box22839_14_gram74_left := by decide +kernel

private def box22839_14_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram74_run64 0 0 0 5 (198005562037428) true).map Grid.toRows)
private def box22839_14_gram74_right : Option (Grid 12) := box22839_14_gram74_rightRows.map Grid.ofRows
private theorem box22839_14_gram74_right_eq : splitChild? row22839Orientation.signs box22839_14_gram74_run64 0 0 0 5 (198005562037428) true = box22839_14_gram74_right := by decide +kernel

private def box22839_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram74_left.bind (run row22839Orientation.signs 25 0xb48585b4b8a484538541b4a0b46084bab8a9a098b8958574b054985395439043605243514051b4a0b960b460954085305310))).map Grid.toRows)
private def box22839_14_gram75_run0 : Option (Grid 12) := box22839_14_gram75_run0Rows.map Grid.ofRows
private theorem box22839_14_gram75_run0_eq : (box22839_14_gram74_left.bind (run row22839Orientation.signs 25 0xb48585b4b8a484538541b4a0b46084bab8a9a098b8958574b054985395439043605243514051b4a0b960b460954085305310)) = box22839_14_gram75_run0 := by decide +kernel

private theorem box22839_14_gram75_run : box22839_14_gram74_left.bind (run row22839Orientation.signs 25 0xb48585b4b8a484538541b4a0b46084bab8a9a098b8958574b054985395439043605243514051b4a0b960b460954085305310) = box22839_14_gram75_run0 :=
  box22839_14_gram75_run0_eq

def box22839_14_gram75 : Tree 12 := .close 25 0xb48585b4b8a484538541b4a0b46084bab8a9a098b8958574b054985395439043605243514051b4a0b960b460954085305310
private theorem box22839_14_gram75_checked : box22839_14_gram75.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram74_left = true :=
  Tree.checkToFrom_close_eq box22839_14_gram75_run (by decide +kernel)

private def box22839_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram74_right.bind (run row22839Orientation.signs 32 0x84ba8475b8a4b854845375328541b4a0b460321084baa098b8957385b8a4a97485749754b0549853845380539543904375327351435140518531b4a0b960b460215095405310))).map Grid.toRows)
private def box22839_14_gram76_run0 : Option (Grid 12) := box22839_14_gram76_run0Rows.map Grid.ofRows
private theorem box22839_14_gram76_run0_eq : (box22839_14_gram74_right.bind (run row22839Orientation.signs 32 0x84ba8475b8a4b854845375328541b4a0b460321084baa098b8957385b8a4a97485749754b0549853845380539543904375327351435140518531b4a0b960b460215095405310)) = box22839_14_gram76_run0 := by decide +kernel

private def box22839_14_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram76_run0.bind (run row22839Orientation.signs 3 0x84ba8475b8a4))).map Grid.toRows)
private def box22839_14_gram76_run32 : Option (Grid 12) := box22839_14_gram76_run32Rows.map Grid.ofRows
private theorem box22839_14_gram76_run32_eq : (box22839_14_gram76_run0.bind (run row22839Orientation.signs 3 0x84ba8475b8a4)) = box22839_14_gram76_run32 := by decide +kernel

private theorem box22839_14_gram76_run : box22839_14_gram74_right.bind (run row22839Orientation.signs 35 0x84ba8475b8a4b854845375328541b4a0b460321084baa098b8957385b8a4a97485749754b0549853845380539543904375327351435140518531b4a0b960b460215095405310) = box22839_14_gram76_run32 :=
  run_from_eq row22839Orientation.signs 32 3 0x84ba8475b8a4b854845375328541b4a0b460321084baa098b8957385b8a4a97485749754b0549853845380539543904375327351435140518531b4a0b960b460215095405310 box22839_14_gram76_run0_eq (box22839_14_gram76_run32_eq)

def box22839_14_gram76 : Tree 12 := .close 35 0x84ba8475b8a4b854845375328541b4a0b460321084baa098b8957385b8a4a97485749754b0549853845380539543904375327351435140518531b4a0b960b460215095405310
private theorem box22839_14_gram76_checked : box22839_14_gram76.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram74_right = true :=
  Tree.checkToFrom_close_eq box22839_14_gram76_run (by decide +kernel)

def box22839_14_gram74 : Tree 12 := .split 93 0x84baa098b89597858574b0549853b4a0b960b46084baa098b895a9748574b05498538053b4a0b960b46084baa098b8959785a9748574b05498538053b4a084baa0b9a098b895b0959785a97485749853b46084bab8959785a7848574b0549853805384bab89585749853b960b46084bab8958574b0549853b46084bab895b09585749853b960b46084bab8958574b054b960b46084bab895b095b054b960b4609754b054985395416490b4609540b0549143b043904343514051 0 5 (198005562037428) box22839_14_gram75 box22839_14_gram76
private theorem box22839_14_gram74_checked : box22839_14_gram74.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram73_left = true :=
  Tree.checkToFrom_split_eq box22839_14_gram74_run box22839_14_gram74_left_eq box22839_14_gram74_right_eq box22839_14_gram75_checked box22839_14_gram76_checked

private def box22839_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram73_right.bind (run row22839Orientation.signs 32 0x84ba8475b8a4b8548541b4a0b46084bab854b054b4a0b46084baa098b895b0549853b4a0b960b460a098a9748574b0549853b4a0b46084baa0b9a098b895b0959785a784a9748574b05498538053b960b46084bab8959785a7848574b054b960b46084bab895b054b960b4609754b0549853857195416490b4609540b09584757154b05495439143b043904343514051b4609540))).map Grid.toRows)
private def box22839_14_gram77_run0 : Option (Grid 12) := box22839_14_gram77_run0Rows.map Grid.ofRows
private theorem box22839_14_gram77_run0_eq : (box22839_14_gram73_right.bind (run row22839Orientation.signs 32 0x84ba8475b8a4b8548541b4a0b46084bab854b054b4a0b46084baa098b895b0549853b4a0b960b460a098a9748574b0549853b4a0b46084baa0b9a098b895b0959785a784a9748574b05498538053b960b46084bab8959785a7848574b054b960b46084bab895b054b960b4609754b0549853857195416490b4609540b09584757154b05495439143b043904343514051b4609540)) = box22839_14_gram77_run0 := by decide +kernel

private def box22839_14_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram77_run0.bind (run row22839Orientation.signs 32 0x84ba8475b8a4b8548541b4a0b46084bab854b054b4a0b46084baa098b895b0549853b4a0b960b460a098a9748574b0549853b4a0b46084baa0b9a098b895b0959785a784a9748574b05498538053b960b46084ba))).map Grid.toRows)
private def box22839_14_gram77_run32 : Option (Grid 12) := box22839_14_gram77_run32Rows.map Grid.ofRows
private theorem box22839_14_gram77_run32_eq : (box22839_14_gram77_run0.bind (run row22839Orientation.signs 32 0x84ba8475b8a4b8548541b4a0b46084bab854b054b4a0b46084baa098b895b0549853b4a0b960b460a098a9748574b0549853b4a0b46084baa0b9a098b895b0959785a784a9748574b05498538053b960b46084ba)) = box22839_14_gram77_run32 := by decide +kernel

private def box22839_14_gram77_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram77_run32.bind (run row22839Orientation.signs 10 0x84ba8475b8a4b8548541b4a0b46084bab854b054))).map Grid.toRows)
private def box22839_14_gram77_run64 : Option (Grid 12) := box22839_14_gram77_run64Rows.map Grid.ofRows
private theorem box22839_14_gram77_run64_eq : (box22839_14_gram77_run32.bind (run row22839Orientation.signs 10 0x84ba8475b8a4b8548541b4a0b46084bab854b054)) = box22839_14_gram77_run64 := by decide +kernel

private theorem box22839_14_gram77_run : box22839_14_gram73_right.bind (run row22839Orientation.signs 74 0x84ba8475b8a4b8548541b4a0b46084bab854b054b4a0b46084baa098b895b0549853b4a0b960b460a098a9748574b0549853b4a0b46084baa0b9a098b895b0959785a784a9748574b05498538053b960b46084bab8959785a7848574b054b960b46084bab895b054b960b4609754b0549853857195416490b4609540b09584757154b05495439143b043904343514051b4609540) = box22839_14_gram77_run64 :=
  run_from_eq row22839Orientation.signs 32 42 0x84ba8475b8a4b8548541b4a0b46084bab854b054b4a0b46084baa098b895b0549853b4a0b960b460a098a9748574b0549853b4a0b46084baa0b9a098b895b0959785a784a9748574b05498538053b960b46084bab8959785a7848574b054b960b46084bab895b054b960b4609754b0549853857195416490b4609540b09584757154b05495439143b043904343514051b4609540 box22839_14_gram77_run0_eq (run_from_eq row22839Orientation.signs 32 10 0x84ba8475b8a4b8548541b4a0b46084bab854b054b4a0b46084baa098b895b0549853b4a0b960b460a098a9748574b0549853b4a0b46084baa0b9a098b895b0959785a784a9748574b05498538053b960b46084ba box22839_14_gram77_run32_eq (box22839_14_gram77_run64_eq))

def box22839_14_gram77 : Tree 12 := .close 74 0x84ba8475b8a4b8548541b4a0b46084bab854b054b4a0b46084baa098b895b0549853b4a0b960b460a098a9748574b0549853b4a0b46084baa0b9a098b895b0959785a784a9748574b05498538053b960b46084bab8959785a7848574b054b960b46084bab895b054b960b4609754b0549853857195416490b4609540b09584757154b05495439143b043904343514051b4609540
private theorem box22839_14_gram77_checked : box22839_14_gram77.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram73_right = true :=
  Tree.checkToFrom_close_eq box22839_14_gram77_run (by decide +kernel)

def box22839_14_gram73 : Tree 12 := .split 31 0xb354b052b460b9a6b295b043a6409240b354a0547532649042503210a587a7439543a0439043605275327351435180514051853132502150954065405310 4 5 (125167176983885) box22839_14_gram74 box22839_14_gram77
private theorem box22839_14_gram73_checked : box22839_14_gram73.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram72_left = true :=
  Tree.checkToFrom_split_eq box22839_14_gram73_run box22839_14_gram73_left_eq box22839_14_gram73_right_eq box22839_14_gram74_checked box22839_14_gram77_checked

private def box22839_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram72_right.bind (run row22839Orientation.signs 9 0xb0437532b9a6b354b4959543914343515310))).map Grid.toRows)
private def box22839_14_gram78_run0 : Option (Grid 12) := box22839_14_gram78_run0Rows.map Grid.ofRows
private theorem box22839_14_gram78_run0_eq : (box22839_14_gram72_right.bind (run row22839Orientation.signs 9 0xb0437532b9a6b354b4959543914343515310)) = box22839_14_gram78_run0 := by decide +kernel

private theorem box22839_14_gram78_run : box22839_14_gram72_right.bind (run row22839Orientation.signs 9 0xb0437532b9a6b354b4959543914343515310) = box22839_14_gram78_run0 :=
  box22839_14_gram78_run0_eq

private def box22839_14_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram78_run0 0 0 4 5 (125167176983885) false).map Grid.toRows)
private def box22839_14_gram78_left : Option (Grid 12) := box22839_14_gram78_leftRows.map Grid.ofRows
private theorem box22839_14_gram78_left_eq : splitChild? row22839Orientation.signs box22839_14_gram78_run0 0 0 4 5 (125167176983885) false = box22839_14_gram78_left := by decide +kernel

private def box22839_14_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram78_run0 0 0 4 5 (125167176983885) true).map Grid.toRows)
private def box22839_14_gram78_right : Option (Grid 12) := box22839_14_gram78_rightRows.map Grid.ofRows
private theorem box22839_14_gram78_right_eq : splitChild? row22839Orientation.signs box22839_14_gram78_run0 0 0 4 5 (125167176983885) true = box22839_14_gram78_right := by decide +kernel

private def box22839_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram78_left.bind (run row22839Orientation.signs 26 0xa587a78484bab895b960b460b054b460b095b054b960b460b054985385716490b460954084757154b0549543a043904343514051))).map Grid.toRows)
private def box22839_14_gram79_run0 : Option (Grid 12) := box22839_14_gram79_run0Rows.map Grid.ofRows
private theorem box22839_14_gram79_run0_eq : (box22839_14_gram78_left.bind (run row22839Orientation.signs 26 0xa587a78484bab895b960b460b054b460b095b054b960b460b054985385716490b460954084757154b0549543a043904343514051)) = box22839_14_gram79_run0 := by decide +kernel

private theorem box22839_14_gram79_run : box22839_14_gram78_left.bind (run row22839Orientation.signs 26 0xa587a78484bab895b960b460b054b460b095b054b960b460b054985385716490b460954084757154b0549543a043904343514051) = box22839_14_gram79_run0 :=
  box22839_14_gram79_run0_eq

private def box22839_14_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram79_run0 0 0 0 5 (205554801840813) false).map Grid.toRows)
private def box22839_14_gram79_left : Option (Grid 12) := box22839_14_gram79_leftRows.map Grid.ofRows
private theorem box22839_14_gram79_left_eq : splitChild? row22839Orientation.signs box22839_14_gram79_run0 0 0 0 5 (205554801840813) false = box22839_14_gram79_left := by decide +kernel

private def box22839_14_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram79_run0 0 0 0 5 (205554801840813) true).map Grid.toRows)
private def box22839_14_gram79_right : Option (Grid 12) := box22839_14_gram79_rightRows.map Grid.ofRows
private theorem box22839_14_gram79_right_eq : splitChild? row22839Orientation.signs box22839_14_gram79_run0 0 0 0 5 (205554801840813) true = box22839_14_gram79_right := by decide +kernel

private def box22839_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram79_left.bind (run row22839Orientation.signs 32 0x804384bab8548541b4a0b46084bab895b8a4b054b4a0b960b460843084baa098b895b05498538532b4a06490b4603210a098b095a9749754b054a054985380539543904360528532803282714351405132502150954065405310))).map Grid.toRows)
private def box22839_14_gram80_run0 : Option (Grid 12) := box22839_14_gram80_run0Rows.map Grid.ofRows
private theorem box22839_14_gram80_run0_eq : (box22839_14_gram79_left.bind (run row22839Orientation.signs 32 0x804384bab8548541b4a0b46084bab895b8a4b054b4a0b960b460843084baa098b895b05498538532b4a06490b4603210a098b095a9749754b054a054985380539543904360528532803282714351405132502150954065405310)) = box22839_14_gram80_run0 := by decide +kernel

private def box22839_14_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram80_run0.bind (run row22839Orientation.signs 13 0x804384bab8548541b4a0b46084bab895b8a4b054b4a0b960b460))).map Grid.toRows)
private def box22839_14_gram80_run32 : Option (Grid 12) := box22839_14_gram80_run32Rows.map Grid.ofRows
private theorem box22839_14_gram80_run32_eq : (box22839_14_gram80_run0.bind (run row22839Orientation.signs 13 0x804384bab8548541b4a0b46084bab895b8a4b054b4a0b960b460)) = box22839_14_gram80_run32 := by decide +kernel

private theorem box22839_14_gram80_run : box22839_14_gram79_left.bind (run row22839Orientation.signs 45 0x804384bab8548541b4a0b46084bab895b8a4b054b4a0b960b460843084baa098b895b05498538532b4a06490b4603210a098b095a9749754b054a054985380539543904360528532803282714351405132502150954065405310) = box22839_14_gram80_run32 :=
  run_from_eq row22839Orientation.signs 32 13 0x804384bab8548541b4a0b46084bab895b8a4b054b4a0b960b460843084baa098b895b05498538532b4a06490b4603210a098b095a9749754b054a054985380539543904360528532803282714351405132502150954065405310 box22839_14_gram80_run0_eq (box22839_14_gram80_run32_eq)

def box22839_14_gram80 : Tree 12 := .close 45 0x804384bab8548541b4a0b46084bab895b8a4b054b4a0b960b460843084baa098b895b05498538532b4a06490b4603210a098b095a9749754b054a054985380539543904360528532803282714351405132502150954065405310
private theorem box22839_14_gram80_checked : box22839_14_gram80.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram79_left = true :=
  Tree.checkToFrom_close_eq box22839_14_gram80_run (by decide +kernel)

private def box22839_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram79_right.bind (run row22839Orientation.signs 32 0x825385438243854184bab895b960b460b054985360428532b4a06490b4603210a098b095a974b054a054985397534253805395439043853275328032827143514051325021505310))).map Grid.toRows)
private def box22839_14_gram81_run0 : Option (Grid 12) := box22839_14_gram81_run0Rows.map Grid.ofRows
private theorem box22839_14_gram81_run0_eq : (box22839_14_gram79_right.bind (run row22839Orientation.signs 32 0x825385438243854184bab895b960b460b054985360428532b4a06490b4603210a098b095a974b054a054985397534253805395439043853275328032827143514051325021505310)) = box22839_14_gram81_run0 := by decide +kernel

private def box22839_14_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram81_run0.bind (run row22839Orientation.signs 4 0x8253854382438541))).map Grid.toRows)
private def box22839_14_gram81_run32 : Option (Grid 12) := box22839_14_gram81_run32Rows.map Grid.ofRows
private theorem box22839_14_gram81_run32_eq : (box22839_14_gram81_run0.bind (run row22839Orientation.signs 4 0x8253854382438541)) = box22839_14_gram81_run32 := by decide +kernel

private theorem box22839_14_gram81_run : box22839_14_gram79_right.bind (run row22839Orientation.signs 36 0x825385438243854184bab895b960b460b054985360428532b4a06490b4603210a098b095a974b054a054985397534253805395439043853275328032827143514051325021505310) = box22839_14_gram81_run32 :=
  run_from_eq row22839Orientation.signs 32 4 0x825385438243854184bab895b960b460b054985360428532b4a06490b4603210a098b095a974b054a054985397534253805395439043853275328032827143514051325021505310 box22839_14_gram81_run0_eq (box22839_14_gram81_run32_eq)

def box22839_14_gram81 : Tree 12 := .close 36 0x825385438243854184bab895b960b460b054985360428532b4a06490b4603210a098b095a974b054a054985397534253805395439043853275328032827143514051325021505310
private theorem box22839_14_gram81_checked : box22839_14_gram81.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram79_right = true :=
  Tree.checkToFrom_close_eq box22839_14_gram81_run (by decide +kernel)

def box22839_14_gram79 : Tree 12 := .split 26 0xa587a78484bab895b960b460b054b460b095b054b960b460b054985385716490b460954084757154b0549543a043904343514051 0 5 (205554801840813) box22839_14_gram80 box22839_14_gram81
private theorem box22839_14_gram79_checked : box22839_14_gram79.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram78_left = true :=
  Tree.checkToFrom_split_eq box22839_14_gram79_run box22839_14_gram79_left_eq box22839_14_gram79_right_eq box22839_14_gram80_checked box22839_14_gram81_checked

private def box22839_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram78_right.bind (run row22839Orientation.signs 32 0xa78484baa587b895a784b960b46084bab895b095b054b960b460b095b054b960b460b095b05498538571b960b460b0957194b054b960b4609785b054753285716490b4603240847597547154b0548093985342539543a0439043435140519541))).map Grid.toRows)
private def box22839_14_gram82_run0 : Option (Grid 12) := box22839_14_gram82_run0Rows.map Grid.ofRows
private theorem box22839_14_gram82_run0_eq : (box22839_14_gram78_right.bind (run row22839Orientation.signs 32 0xa78484baa587b895a784b960b46084bab895b095b054b960b460b095b054b960b460b095b05498538571b960b460b0957194b054b960b4609785b054753285716490b4603240847597547154b0548093985342539543a0439043435140519541)) = box22839_14_gram82_run0 := by decide +kernel

private def box22839_14_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram82_run0.bind (run row22839Orientation.signs 16 0xa78484baa587b895a784b960b46084bab895b095b054b960b460b095b054b960))).map Grid.toRows)
private def box22839_14_gram82_run32 : Option (Grid 12) := box22839_14_gram82_run32Rows.map Grid.ofRows
private theorem box22839_14_gram82_run32_eq : (box22839_14_gram82_run0.bind (run row22839Orientation.signs 16 0xa78484baa587b895a784b960b46084bab895b095b054b960b460b095b054b960)) = box22839_14_gram82_run32 := by decide +kernel

private theorem box22839_14_gram82_run : box22839_14_gram78_right.bind (run row22839Orientation.signs 48 0xa78484baa587b895a784b960b46084bab895b095b054b960b460b095b054b960b460b095b05498538571b960b460b0957194b054b960b4609785b054753285716490b4603240847597547154b0548093985342539543a0439043435140519541) = box22839_14_gram82_run32 :=
  run_from_eq row22839Orientation.signs 32 16 0xa78484baa587b895a784b960b46084bab895b095b054b960b460b095b054b960b460b095b05498538571b960b460b0957194b054b960b4609785b054753285716490b4603240847597547154b0548093985342539543a0439043435140519541 box22839_14_gram82_run0_eq (box22839_14_gram82_run32_eq)

private def box22839_14_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram82_run32 0 0 0 5 (205554801840813) false).map Grid.toRows)
private def box22839_14_gram82_left : Option (Grid 12) := box22839_14_gram82_leftRows.map Grid.ofRows
private theorem box22839_14_gram82_left_eq : splitChild? row22839Orientation.signs box22839_14_gram82_run32 0 0 0 5 (205554801840813) false = box22839_14_gram82_left := by decide +kernel

private def box22839_14_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram82_run32 0 0 0 5 (205554801840813) true).map Grid.toRows)
private def box22839_14_gram82_right : Option (Grid 12) := box22839_14_gram82_rightRows.map Grid.ofRows
private theorem box22839_14_gram82_right_eq : splitChild? row22839Orientation.signs box22839_14_gram82_run32 0 0 0 5 (205554801840813) true = box22839_14_gram82_right := by decide +kernel

private def box22839_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram82_left.bind (run row22839Orientation.signs 32 0x8043845185ba84baa5b9b895a5b4b8a4a584a9748574985385328271b4a0b960b460843084baa098b895a784a97497547154b054985380536042853275328271b4a06490b960b460425095408430321084baa098b895b095a97497547154b054a054985342538053954390436052853275328271735143514051853132502150954065405310))).map Grid.toRows)
private def box22839_14_gram83_run0 : Option (Grid 12) := box22839_14_gram83_run0Rows.map Grid.ofRows
private theorem box22839_14_gram83_run0_eq : (box22839_14_gram82_left.bind (run row22839Orientation.signs 32 0x8043845185ba84baa5b9b895a5b4b8a4a584a9748574985385328271b4a0b960b460843084baa098b895a784a97497547154b054985380536042853275328271b4a06490b960b460425095408430321084baa098b895b095a97497547154b054a054985342538053954390436052853275328271735143514051853132502150954065405310)) = box22839_14_gram83_run0 := by decide +kernel

private def box22839_14_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram83_run0.bind (run row22839Orientation.signs 32 0x8043845185ba84baa5b9b895a5b4b8a4a584a9748574985385328271b4a0b960b460843084baa098b895a784a97497547154b054985380536042853275328271b4a06490b960))).map Grid.toRows)
private def box22839_14_gram83_run32 : Option (Grid 12) := box22839_14_gram83_run32Rows.map Grid.ofRows
private theorem box22839_14_gram83_run32_eq : (box22839_14_gram83_run0.bind (run row22839Orientation.signs 32 0x8043845185ba84baa5b9b895a5b4b8a4a584a9748574985385328271b4a0b960b460843084baa098b895a784a97497547154b054985380536042853275328271b4a06490b960)) = box22839_14_gram83_run32 := by decide +kernel

private def box22839_14_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram83_run32.bind (run row22839Orientation.signs 3 0x8043845185ba))).map Grid.toRows)
private def box22839_14_gram83_run64 : Option (Grid 12) := box22839_14_gram83_run64Rows.map Grid.ofRows
private theorem box22839_14_gram83_run64_eq : (box22839_14_gram83_run32.bind (run row22839Orientation.signs 3 0x8043845185ba)) = box22839_14_gram83_run64 := by decide +kernel

private theorem box22839_14_gram83_run : box22839_14_gram82_left.bind (run row22839Orientation.signs 67 0x8043845185ba84baa5b9b895a5b4b8a4a584a9748574985385328271b4a0b960b460843084baa098b895a784a97497547154b054985380536042853275328271b4a06490b960b460425095408430321084baa098b895b095a97497547154b054a054985342538053954390436052853275328271735143514051853132502150954065405310) = box22839_14_gram83_run64 :=
  run_from_eq row22839Orientation.signs 32 35 0x8043845185ba84baa5b9b895a5b4b8a4a584a9748574985385328271b4a0b960b460843084baa098b895a784a97497547154b054985380536042853275328271b4a06490b960b460425095408430321084baa098b895b095a97497547154b054a054985342538053954390436052853275328271735143514051853132502150954065405310 box22839_14_gram83_run0_eq (run_from_eq row22839Orientation.signs 32 3 0x8043845185ba84baa5b9b895a5b4b8a4a584a9748574985385328271b4a0b960b460843084baa098b895a784a97497547154b054985380536042853275328271b4a06490b960 box22839_14_gram83_run32_eq (box22839_14_gram83_run64_eq))

def box22839_14_gram83 : Tree 12 := .close 67 0x8043845185ba84baa5b9b895a5b4b8a4a584a9748574985385328271b4a0b960b460843084baa098b895a784a97497547154b054985380536042853275328271b4a06490b960b460425095408430321084baa098b895b095a97497547154b054a054985342538053954390436052853275328271735143514051853132502150954065405310
private theorem box22839_14_gram83_checked : box22839_14_gram83.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram82_left = true :=
  Tree.checkToFrom_close_eq box22839_14_gram83_run (by decide +kernel)

private def box22839_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram82_right.bind (run row22839Orientation.signs 32 0x854185ba84baa5b9b89585b4b8a4a584b4a0b960b460843084bab895b0549853805360428532b4a06490b960b4603210a098b095a974a054985342538053954390438532827143514051325021505310))).map Grid.toRows)
private def box22839_14_gram84_run0 : Option (Grid 12) := box22839_14_gram84_run0Rows.map Grid.ofRows
private theorem box22839_14_gram84_run0_eq : (box22839_14_gram82_right.bind (run row22839Orientation.signs 32 0x854185ba84baa5b9b89585b4b8a4a584b4a0b960b460843084bab895b0549853805360428532b4a06490b960b4603210a098b095a974a054985342538053954390438532827143514051325021505310)) = box22839_14_gram84_run0 := by decide +kernel

private def box22839_14_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram84_run0.bind (run row22839Orientation.signs 8 0x854185ba84baa5b9b89585b4b8a4a584))).map Grid.toRows)
private def box22839_14_gram84_run32 : Option (Grid 12) := box22839_14_gram84_run32Rows.map Grid.ofRows
private theorem box22839_14_gram84_run32_eq : (box22839_14_gram84_run0.bind (run row22839Orientation.signs 8 0x854185ba84baa5b9b89585b4b8a4a584)) = box22839_14_gram84_run32 := by decide +kernel

private theorem box22839_14_gram84_run : box22839_14_gram82_right.bind (run row22839Orientation.signs 40 0x854185ba84baa5b9b89585b4b8a4a584b4a0b960b460843084bab895b0549853805360428532b4a06490b960b4603210a098b095a974a054985342538053954390438532827143514051325021505310) = box22839_14_gram84_run32 :=
  run_from_eq row22839Orientation.signs 32 8 0x854185ba84baa5b9b89585b4b8a4a584b4a0b960b460843084bab895b0549853805360428532b4a06490b960b4603210a098b095a974a054985342538053954390438532827143514051325021505310 box22839_14_gram84_run0_eq (box22839_14_gram84_run32_eq)

def box22839_14_gram84 : Tree 12 := .close 40 0x854185ba84baa5b9b89585b4b8a4a584b4a0b960b460843084bab895b0549853805360428532b4a06490b960b4603210a098b095a974a054985342538053954390438532827143514051325021505310
private theorem box22839_14_gram84_checked : box22839_14_gram84.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram82_right = true :=
  Tree.checkToFrom_close_eq box22839_14_gram84_run (by decide +kernel)

def box22839_14_gram82 : Tree 12 := .split 48 0xa78484baa587b895a784b960b46084bab895b095b054b960b460b095b054b960b460b095b05498538571b960b460b0957194b054b960b4609785b054753285716490b4603240847597547154b0548093985342539543a0439043435140519541 0 5 (205554801840813) box22839_14_gram83 box22839_14_gram84
private theorem box22839_14_gram82_checked : box22839_14_gram82.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram78_right = true :=
  Tree.checkToFrom_split_eq box22839_14_gram82_run box22839_14_gram82_left_eq box22839_14_gram82_right_eq box22839_14_gram83_checked box22839_14_gram84_checked

def box22839_14_gram78 : Tree 12 := .split 9 0xb0437532b9a6b354b4959543914343515310 4 5 (125167176983885) box22839_14_gram79 box22839_14_gram82
private theorem box22839_14_gram78_checked : box22839_14_gram78.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram72_right = true :=
  Tree.checkToFrom_split_eq box22839_14_gram78_run box22839_14_gram78_left_eq box22839_14_gram78_right_eq box22839_14_gram79_checked box22839_14_gram82_checked

def box22839_14_gram72 : Tree 12 := .split 0 0x0 0 5 (201780181939121) box22839_14_gram73 box22839_14_gram78
theorem box22839_14_gram72_checked : box22839_14_gram72.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram60_right = true :=
  Tree.checkToFrom_split_eq box22839_14_gram72_run box22839_14_gram72_left_eq box22839_14_gram72_right_eq box22839_14_gram73_checked box22839_14_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
