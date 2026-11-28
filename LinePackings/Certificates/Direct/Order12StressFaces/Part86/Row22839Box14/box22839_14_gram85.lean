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
private theorem box22839_14_gram85_run : box22839_14_gram51_right.bind (run row22839Orientation.signs 0 0x0) = box22839_14_gram51_right :=
  run_from_zero row22839Orientation.signs 0 box22839_14_gram51_right

private def box22839_14_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram51_right 0 0 0 5 (194230942135736) false).map Grid.toRows)
private def box22839_14_gram85_left : Option (Grid 12) := box22839_14_gram85_leftRows.map Grid.ofRows
private theorem box22839_14_gram85_left_eq : splitChild? row22839Orientation.signs box22839_14_gram51_right 0 0 0 5 (194230942135736) false = box22839_14_gram85_left := by decide +kernel

private def box22839_14_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram51_right 0 0 0 5 (194230942135736) true).map Grid.toRows)
private def box22839_14_gram85_right : Option (Grid 12) := box22839_14_gram85_rightRows.map Grid.ofRows
private theorem box22839_14_gram85_right_eq : splitChild? row22839Orientation.signs box22839_14_gram51_right 0 0 0 5 (194230942135736) true = box22839_14_gram85_right := by decide +kernel

private def box22839_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram85_left.bind (run row22839Orientation.signs 7 0x6490914360524351805165405310))).map Grid.toRows)
private def box22839_14_gram86_run0 : Option (Grid 12) := box22839_14_gram86_run0Rows.map Grid.ofRows
private theorem box22839_14_gram86_run0_eq : (box22839_14_gram85_left.bind (run row22839Orientation.signs 7 0x6490914360524351805165405310)) = box22839_14_gram86_run0 := by decide +kernel

private theorem box22839_14_gram86_run : box22839_14_gram85_left.bind (run row22839Orientation.signs 7 0x6490914360524351805165405310) = box22839_14_gram86_run0 :=
  box22839_14_gram86_run0_eq

private def box22839_14_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram86_run0 0 0 4 5 (138527600399347) false).map Grid.toRows)
private def box22839_14_gram86_left : Option (Grid 12) := box22839_14_gram86_leftRows.map Grid.ofRows
private theorem box22839_14_gram86_left_eq : splitChild? row22839Orientation.signs box22839_14_gram86_run0 0 0 4 5 (138527600399347) false = box22839_14_gram86_left := by decide +kernel

private def box22839_14_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram86_run0 0 0 4 5 (138527600399347) true).map Grid.toRows)
private def box22839_14_gram86_right : Option (Grid 12) := box22839_14_gram86_rightRows.map Grid.ofRows
private theorem box22839_14_gram86_right_eq : splitChild? row22839Orientation.signs box22839_14_gram86_run0 0 0 4 5 (138527600399347) true = box22839_14_gram86_right := by decide +kernel

private def box22839_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram86_left.bind (run row22839Orientation.signs 9 0x85717194b15497859754b4609540a7434051))).map Grid.toRows)
private def box22839_14_gram87_run0 : Option (Grid 12) := box22839_14_gram87_run0Rows.map Grid.ofRows
private theorem box22839_14_gram87_run0_eq : (box22839_14_gram86_left.bind (run row22839Orientation.signs 9 0x85717194b15497859754b4609540a7434051)) = box22839_14_gram87_run0 := by decide +kernel

private theorem box22839_14_gram87_run : box22839_14_gram86_left.bind (run row22839Orientation.signs 9 0x85717194b15497859754b4609540a7434051) = box22839_14_gram87_run0 :=
  box22839_14_gram87_run0_eq

private def box22839_14_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram87_run0 0 0 0 5 (186681702332351) false).map Grid.toRows)
private def box22839_14_gram87_left : Option (Grid 12) := box22839_14_gram87_leftRows.map Grid.ofRows
private theorem box22839_14_gram87_left_eq : splitChild? row22839Orientation.signs box22839_14_gram87_run0 0 0 0 5 (186681702332351) false = box22839_14_gram87_left := by decide +kernel

private def box22839_14_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram87_run0 0 0 0 5 (186681702332351) true).map Grid.toRows)
private def box22839_14_gram87_right : Option (Grid 12) := box22839_14_gram87_rightRows.map Grid.ofRows
private theorem box22839_14_gram87_right_eq : splitChild? row22839Orientation.signs box22839_14_gram87_run0 0 0 0 5 (186681702332351) true = box22839_14_gram87_right := by decide +kernel

private def box22839_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram87_left.bind (run row22839Orientation.signs 32 0x40b6b485b8a4b0a4a08485748053b4a0b46084baa098b895a974a754b05498539753b960b460a587b9a6a784b054a054857375326490b460954084303210a5877385847580536052753273514351b05140518531325021505310))).map Grid.toRows)
private def box22839_14_gram88_run0 : Option (Grid 12) := box22839_14_gram88_run0Rows.map Grid.ofRows
private theorem box22839_14_gram88_run0_eq : (box22839_14_gram87_left.bind (run row22839Orientation.signs 32 0x40b6b485b8a4b0a4a08485748053b4a0b46084baa098b895a974a754b05498539753b960b460a587b9a6a784b054a054857375326490b460954084303210a5877385847580536052753273514351b05140518531325021505310)) = box22839_14_gram88_run0 := by decide +kernel

private def box22839_14_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram88_run0.bind (run row22839Orientation.signs 13 0x40b6b485b8a4b0a4a08485748053b4a0b46084baa098b895a974))).map Grid.toRows)
private def box22839_14_gram88_run32 : Option (Grid 12) := box22839_14_gram88_run32Rows.map Grid.ofRows
private theorem box22839_14_gram88_run32_eq : (box22839_14_gram88_run0.bind (run row22839Orientation.signs 13 0x40b6b485b8a4b0a4a08485748053b4a0b46084baa098b895a974)) = box22839_14_gram88_run32 := by decide +kernel

private theorem box22839_14_gram88_run : box22839_14_gram87_left.bind (run row22839Orientation.signs 45 0x40b6b485b8a4b0a4a08485748053b4a0b46084baa098b895a974a754b05498539753b960b460a587b9a6a784b054a054857375326490b460954084303210a5877385847580536052753273514351b05140518531325021505310) = box22839_14_gram88_run32 :=
  run_from_eq row22839Orientation.signs 32 13 0x40b6b485b8a4b0a4a08485748053b4a0b46084baa098b895a974a754b05498539753b960b460a587b9a6a784b054a054857375326490b460954084303210a5877385847580536052753273514351b05140518531325021505310 box22839_14_gram88_run0_eq (box22839_14_gram88_run32_eq)

def box22839_14_gram88 : Tree 12 := .close 45 0x40b6b485b8a4b0a4a08485748053b4a0b46084baa098b895a974a754b05498539753b960b460a587b9a6a784b054a054857375326490b460954084303210a5877385847580536052753273514351b05140518531325021505310
private theorem box22839_14_gram88_checked : box22839_14_gram88.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram87_left = true :=
  Tree.checkToFrom_close_eq box22839_14_gram88_run (by decide +kernel)

private def box22839_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram87_right.bind (run row22839Orientation.signs 32 0x40b6b485b8a4b0a4a08485748541b4a0b46084baa098a974b854b05498538053b46084bab4a8b8959785b8a4a7848574b054b960b46084bab895b054b960b460b05498538532b460b9a684759754b054a0548253b052753295416490b4603210a587b295914390437532827173514351b0514051853192313250215095405310))).map Grid.toRows)
private def box22839_14_gram89_run0 : Option (Grid 12) := box22839_14_gram89_run0Rows.map Grid.ofRows
private theorem box22839_14_gram89_run0_eq : (box22839_14_gram87_right.bind (run row22839Orientation.signs 32 0x40b6b485b8a4b0a4a08485748541b4a0b46084baa098a974b854b05498538053b46084bab4a8b8959785b8a4a7848574b054b960b46084bab895b054b960b460b05498538532b460b9a684759754b054a0548253b052753295416490b4603210a587b295914390437532827173514351b0514051853192313250215095405310)) = box22839_14_gram89_run0 := by decide +kernel

private def box22839_14_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram89_run0.bind (run row22839Orientation.signs 32 0x40b6b485b8a4b0a4a08485748541b4a0b46084baa098a974b854b05498538053b46084bab4a8b8959785b8a4a7848574b054b960b46084bab895b054b960b460))).map Grid.toRows)
private def box22839_14_gram89_run32 : Option (Grid 12) := box22839_14_gram89_run32Rows.map Grid.ofRows
private theorem box22839_14_gram89_run32_eq : (box22839_14_gram89_run0.bind (run row22839Orientation.signs 32 0x40b6b485b8a4b0a4a08485748541b4a0b46084baa098a974b854b05498538053b46084bab4a8b8959785b8a4a7848574b054b960b46084bab895b054b960b460)) = box22839_14_gram89_run32 := by decide +kernel

private theorem box22839_14_gram89_run : box22839_14_gram87_right.bind (run row22839Orientation.signs 64 0x40b6b485b8a4b0a4a08485748541b4a0b46084baa098a974b854b05498538053b46084bab4a8b8959785b8a4a7848574b054b960b46084bab895b054b960b460b05498538532b460b9a684759754b054a0548253b052753295416490b4603210a587b295914390437532827173514351b0514051853192313250215095405310) = box22839_14_gram89_run32 :=
  run_from_eq row22839Orientation.signs 32 32 0x40b6b485b8a4b0a4a08485748541b4a0b46084baa098a974b854b05498538053b46084bab4a8b8959785b8a4a7848574b054b960b46084bab895b054b960b460b05498538532b460b9a684759754b054a0548253b052753295416490b4603210a587b295914390437532827173514351b0514051853192313250215095405310 box22839_14_gram89_run0_eq (box22839_14_gram89_run32_eq)

def box22839_14_gram89 : Tree 12 := .close 64 0x40b6b485b8a4b0a4a08485748541b4a0b46084baa098a974b854b05498538053b46084bab4a8b8959785b8a4a7848574b054b960b46084bab895b054b960b460b05498538532b460b9a684759754b054a0548253b052753295416490b4603210a587b295914390437532827173514351b0514051853192313250215095405310
private theorem box22839_14_gram89_checked : box22839_14_gram89.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram87_right = true :=
  Tree.checkToFrom_close_eq box22839_14_gram89_run (by decide +kernel)

def box22839_14_gram87 : Tree 12 := .split 9 0x85717194b15497859754b4609540a7434051 0 5 (186681702332351) box22839_14_gram88 box22839_14_gram89
private theorem box22839_14_gram87_checked : box22839_14_gram87.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram86_left = true :=
  Tree.checkToFrom_split_eq box22839_14_gram87_run box22839_14_gram87_left_eq box22839_14_gram87_right_eq box22839_14_gram88_checked box22839_14_gram89_checked

private def box22839_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram86_right.bind (run row22839Orientation.signs 19 0xa587b9a68571b460a798b052b295987571947532954092403240978597544253435140519541))).map Grid.toRows)
private def box22839_14_gram90_run0 : Option (Grid 12) := box22839_14_gram90_run0Rows.map Grid.ofRows
private theorem box22839_14_gram90_run0_eq : (box22839_14_gram86_right.bind (run row22839Orientation.signs 19 0xa587b9a68571b460a798b052b295987571947532954092403240978597544253435140519541)) = box22839_14_gram90_run0 := by decide +kernel

private theorem box22839_14_gram90_run : box22839_14_gram86_right.bind (run row22839Orientation.signs 19 0xa587b9a68571b460a798b052b295987571947532954092403240978597544253435140519541) = box22839_14_gram90_run0 :=
  box22839_14_gram90_run0_eq

private def box22839_14_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram90_run0 0 0 0 5 (186681702332351) false).map Grid.toRows)
private def box22839_14_gram90_left : Option (Grid 12) := box22839_14_gram90_leftRows.map Grid.ofRows
private theorem box22839_14_gram90_left_eq : splitChild? row22839Orientation.signs box22839_14_gram90_run0 0 0 0 5 (186681702332351) false = box22839_14_gram90_left := by decide +kernel

private def box22839_14_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram90_run0 0 0 0 5 (186681702332351) true).map Grid.toRows)
private def box22839_14_gram90_right : Option (Grid 12) := box22839_14_gram90_rightRows.map Grid.ofRows
private theorem box22839_14_gram90_right_eq : splitChild? row22839Orientation.signs box22839_14_gram90_run0 0 0 0 5 (186681702332351) true = box22839_14_gram90_right := by decide +kernel

private def box22839_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram90_left.bind (run row22839Orientation.signs 32 0x90a8a9b6a0b690b6b096b985b8a4b0a4b85485736052a6b0b4a0b460a640654084baa098b89573858475a9749754b0549853975380536052753295416490b960b460954065403210a798b054a054857398539543914390436052735143514051853121505310))).map Grid.toRows)
private def box22839_14_gram91_run0 : Option (Grid 12) := box22839_14_gram91_run0Rows.map Grid.ofRows
private theorem box22839_14_gram91_run0_eq : (box22839_14_gram90_left.bind (run row22839Orientation.signs 32 0x90a8a9b6a0b690b6b096b985b8a4b0a4b85485736052a6b0b4a0b460a640654084baa098b89573858475a9749754b0549853975380536052753295416490b960b460954065403210a798b054a054857398539543914390436052735143514051853121505310)) = box22839_14_gram91_run0 := by decide +kernel

private def box22839_14_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram91_run0.bind (run row22839Orientation.signs 19 0x90a8a9b6a0b690b6b096b985b8a4b0a4b85485736052a6b0b4a0b460a640654084baa098b895))).map Grid.toRows)
private def box22839_14_gram91_run32 : Option (Grid 12) := box22839_14_gram91_run32Rows.map Grid.ofRows
private theorem box22839_14_gram91_run32_eq : (box22839_14_gram91_run0.bind (run row22839Orientation.signs 19 0x90a8a9b6a0b690b6b096b985b8a4b0a4b85485736052a6b0b4a0b460a640654084baa098b895)) = box22839_14_gram91_run32 := by decide +kernel

private theorem box22839_14_gram91_run : box22839_14_gram90_left.bind (run row22839Orientation.signs 51 0x90a8a9b6a0b690b6b096b985b8a4b0a4b85485736052a6b0b4a0b460a640654084baa098b89573858475a9749754b0549853975380536052753295416490b960b460954065403210a798b054a054857398539543914390436052735143514051853121505310) = box22839_14_gram91_run32 :=
  run_from_eq row22839Orientation.signs 32 19 0x90a8a9b6a0b690b6b096b985b8a4b0a4b85485736052a6b0b4a0b460a640654084baa098b89573858475a9749754b0549853975380536052753295416490b960b460954065403210a798b054a054857398539543914390436052735143514051853121505310 box22839_14_gram91_run0_eq (box22839_14_gram91_run32_eq)

def box22839_14_gram91 : Tree 12 := .close 51 0x90a8a9b6a0b690b6b096b985b8a4b0a4b85485736052a6b0b4a0b460a640654084baa098b89573858475a9749754b0549853975380536052753295416490b960b460954065403210a798b054a054857398539543914390436052735143514051853121505310
private theorem box22839_14_gram91_checked : box22839_14_gram91.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram90_left = true :=
  Tree.checkToFrom_close_eq box22839_14_gram91_run (by decide +kernel)

private def box22839_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram90_right.bind (run row22839Orientation.signs 32 0xb096b985b8a4b0a4a0848574b854b46084bab895b0546052b4a06490b960b4606540a098b09598758475a974b054805360526490b960b46095406540b054a0549043605275327351435140518531325065405310))).map Grid.toRows)
private def box22839_14_gram92_run0 : Option (Grid 12) := box22839_14_gram92_run0Rows.map Grid.ofRows
private theorem box22839_14_gram92_run0_eq : (box22839_14_gram90_right.bind (run row22839Orientation.signs 32 0xb096b985b8a4b0a4a0848574b854b46084bab895b0546052b4a06490b960b4606540a098b09598758475a974b054805360526490b960b46095406540b054a0549043605275327351435140518531325065405310)) = box22839_14_gram92_run0 := by decide +kernel

private def box22839_14_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram92_run0.bind (run row22839Orientation.signs 10 0xb096b985b8a4b0a4a0848574b854b46084bab895))).map Grid.toRows)
private def box22839_14_gram92_run32 : Option (Grid 12) := box22839_14_gram92_run32Rows.map Grid.ofRows
private theorem box22839_14_gram92_run32_eq : (box22839_14_gram92_run0.bind (run row22839Orientation.signs 10 0xb096b985b8a4b0a4a0848574b854b46084bab895)) = box22839_14_gram92_run32 := by decide +kernel

private theorem box22839_14_gram92_run : box22839_14_gram90_right.bind (run row22839Orientation.signs 42 0xb096b985b8a4b0a4a0848574b854b46084bab895b0546052b4a06490b960b4606540a098b09598758475a974b054805360526490b960b46095406540b054a0549043605275327351435140518531325065405310) = box22839_14_gram92_run32 :=
  run_from_eq row22839Orientation.signs 32 10 0xb096b985b8a4b0a4a0848574b854b46084bab895b0546052b4a06490b960b4606540a098b09598758475a974b054805360526490b960b46095406540b054a0549043605275327351435140518531325065405310 box22839_14_gram92_run0_eq (box22839_14_gram92_run32_eq)

def box22839_14_gram92 : Tree 12 := .close 42 0xb096b985b8a4b0a4a0848574b854b46084bab895b0546052b4a06490b960b4606540a098b09598758475a974b054805360526490b960b46095406540b054a0549043605275327351435140518531325065405310
private theorem box22839_14_gram92_checked : box22839_14_gram92.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram90_right = true :=
  Tree.checkToFrom_close_eq box22839_14_gram92_run (by decide +kernel)

def box22839_14_gram90 : Tree 12 := .split 19 0xa587b9a68571b460a798b052b295987571947532954092403240978597544253435140519541 0 5 (186681702332351) box22839_14_gram91 box22839_14_gram92
private theorem box22839_14_gram90_checked : box22839_14_gram90.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram86_right = true :=
  Tree.checkToFrom_split_eq box22839_14_gram90_run box22839_14_gram90_left_eq box22839_14_gram90_right_eq box22839_14_gram91_checked box22839_14_gram92_checked

def box22839_14_gram86 : Tree 12 := .split 7 0x6490914360524351805165405310 4 5 (138527600399347) box22839_14_gram87 box22839_14_gram90
private theorem box22839_14_gram86_checked : box22839_14_gram86.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram85_left = true :=
  Tree.checkToFrom_split_eq box22839_14_gram86_run box22839_14_gram86_left_eq box22839_14_gram86_right_eq box22839_14_gram87_checked box22839_14_gram90_checked

private def box22839_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram85_right.bind (run row22839Orientation.signs 3 0x914343515310))).map Grid.toRows)
private def box22839_14_gram93_run0 : Option (Grid 12) := box22839_14_gram93_run0Rows.map Grid.ofRows
private theorem box22839_14_gram93_run0_eq : (box22839_14_gram85_right.bind (run row22839Orientation.signs 3 0x914343515310)) = box22839_14_gram93_run0 := by decide +kernel

private theorem box22839_14_gram93_run : box22839_14_gram85_right.bind (run row22839Orientation.signs 3 0x914343515310) = box22839_14_gram93_run0 :=
  box22839_14_gram93_run0_eq

private def box22839_14_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram93_run0 0 0 4 5 (138527600399347) false).map Grid.toRows)
private def box22839_14_gram93_left : Option (Grid 12) := box22839_14_gram93_leftRows.map Grid.ofRows
private theorem box22839_14_gram93_left_eq : splitChild? row22839Orientation.signs box22839_14_gram93_run0 0 0 4 5 (138527600399347) false = box22839_14_gram93_left := by decide +kernel

private def box22839_14_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram93_run0 0 0 4 5 (138527600399347) true).map Grid.toRows)
private def box22839_14_gram93_right : Option (Grid 12) := box22839_14_gram93_rightRows.map Grid.ofRows
private theorem box22839_14_gram93_right_eq : splitChild? row22839Orientation.signs box22839_14_gram93_run0 0 0 4 5 (138527600399347) true = box22839_14_gram93_right := by decide +kernel

private def box22839_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram93_left.bind (run row22839Orientation.signs 2 0x97549541))).map Grid.toRows)
private def box22839_14_gram94_run0 : Option (Grid 12) := box22839_14_gram94_run0Rows.map Grid.ofRows
private theorem box22839_14_gram94_run0_eq : (box22839_14_gram93_left.bind (run row22839Orientation.signs 2 0x97549541)) = box22839_14_gram94_run0 := by decide +kernel

private theorem box22839_14_gram94_run : box22839_14_gram93_left.bind (run row22839Orientation.signs 2 0x97549541) = box22839_14_gram94_run0 :=
  box22839_14_gram94_run0_eq

private def box22839_14_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram94_run0 0 0 0 5 (201780181939121) false).map Grid.toRows)
private def box22839_14_gram94_left : Option (Grid 12) := box22839_14_gram94_leftRows.map Grid.ofRows
private theorem box22839_14_gram94_left_eq : splitChild? row22839Orientation.signs box22839_14_gram94_run0 0 0 0 5 (201780181939121) false = box22839_14_gram94_left := by decide +kernel

private def box22839_14_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram94_run0 0 0 0 5 (201780181939121) true).map Grid.toRows)
private def box22839_14_gram94_right : Option (Grid 12) := box22839_14_gram94_rightRows.map Grid.ofRows
private theorem box22839_14_gram94_right_eq : splitChild? row22839Orientation.signs box22839_14_gram94_run0 0 0 0 5 (201780181939121) true = box22839_14_gram94_right := by decide +kernel

private def box22839_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram94_left.bind (run row22839Orientation.signs 32 0xa587a784b054b46084bab895b095b960b460b054b460b095b054b960b460b054985380538571b460b9a684757194b054b052954164903210b495b2959785954391439043605275327351435180514051853192313250215065405310))).map Grid.toRows)
private def box22839_14_gram95_run0 : Option (Grid 12) := box22839_14_gram95_run0Rows.map Grid.ofRows
private theorem box22839_14_gram95_run0_eq : (box22839_14_gram94_left.bind (run row22839Orientation.signs 32 0xa587a784b054b46084bab895b095b960b460b054b460b095b054b960b460b054985380538571b460b9a684757194b054b052954164903210b495b2959785954391439043605275327351435180514051853192313250215065405310)) = box22839_14_gram95_run0 := by decide +kernel

private def box22839_14_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram95_run0.bind (run row22839Orientation.signs 14 0xa587a784b054b46084bab895b095b960b460b054b460b095b054b960))).map Grid.toRows)
private def box22839_14_gram95_run32 : Option (Grid 12) := box22839_14_gram95_run32Rows.map Grid.ofRows
private theorem box22839_14_gram95_run32_eq : (box22839_14_gram95_run0.bind (run row22839Orientation.signs 14 0xa587a784b054b46084bab895b095b960b460b054b460b095b054b960)) = box22839_14_gram95_run32 := by decide +kernel

private theorem box22839_14_gram95_run : box22839_14_gram94_left.bind (run row22839Orientation.signs 46 0xa587a784b054b46084bab895b095b960b460b054b460b095b054b960b460b054985380538571b460b9a684757194b054b052954164903210b495b2959785954391439043605275327351435180514051853192313250215065405310) = box22839_14_gram95_run32 :=
  run_from_eq row22839Orientation.signs 32 14 0xa587a784b054b46084bab895b095b960b460b054b460b095b054b960b460b054985380538571b460b9a684757194b054b052954164903210b495b2959785954391439043605275327351435180514051853192313250215065405310 box22839_14_gram95_run0_eq (box22839_14_gram95_run32_eq)

private def box22839_14_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram95_run32 0 0 4 5 (134074125927526) false).map Grid.toRows)
private def box22839_14_gram95_left : Option (Grid 12) := box22839_14_gram95_leftRows.map Grid.ofRows
private theorem box22839_14_gram95_left_eq : splitChild? row22839Orientation.signs box22839_14_gram95_run32 0 0 4 5 (134074125927526) false = box22839_14_gram95_left := by decide +kernel

private def box22839_14_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram95_run32 0 0 4 5 (134074125927526) true).map Grid.toRows)
private def box22839_14_gram95_right : Option (Grid 12) := box22839_14_gram95_rightRows.map Grid.ofRows
private theorem box22839_14_gram95_right_eq : splitChild? row22839Orientation.signs box22839_14_gram95_run32 0 0 4 5 (134074125927526) true = box22839_14_gram95_right := by decide +kernel

private def box22839_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram95_left.bind (run row22839Orientation.signs 32 0x85438451854185ba84baa5b9a5b4b8a4a584b854b4a0b960b46084baa098b0549853b4a0b460a098b895a9748574b0549853b4a084baa098b895b095a784a97485749853b960b46084bab895a784b05495416490b960b46084bab8959754b054a05491439043435140519541))).map Grid.toRows)
private def box22839_14_gram96_run0 : Option (Grid 12) := box22839_14_gram96_run0Rows.map Grid.ofRows
private theorem box22839_14_gram96_run0_eq : (box22839_14_gram95_left.bind (run row22839Orientation.signs 32 0x85438451854185ba84baa5b9a5b4b8a4a584b854b4a0b960b46084baa098b0549853b4a0b460a098b895a9748574b0549853b4a084baa098b895b095a784a97485749853b960b46084bab895a784b05495416490b960b46084bab8959754b054a05491439043435140519541)) = box22839_14_gram96_run0 := by decide +kernel

private def box22839_14_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram96_run0.bind (run row22839Orientation.signs 22 0x85438451854185ba84baa5b9a5b4b8a4a584b854b4a0b960b46084baa098b0549853b4a0b460a098b895a974))).map Grid.toRows)
private def box22839_14_gram96_run32 : Option (Grid 12) := box22839_14_gram96_run32Rows.map Grid.ofRows
private theorem box22839_14_gram96_run32_eq : (box22839_14_gram96_run0.bind (run row22839Orientation.signs 22 0x85438451854185ba84baa5b9a5b4b8a4a584b854b4a0b960b46084baa098b0549853b4a0b460a098b895a974)) = box22839_14_gram96_run32 := by decide +kernel

private theorem box22839_14_gram96_run : box22839_14_gram95_left.bind (run row22839Orientation.signs 54 0x85438451854185ba84baa5b9a5b4b8a4a584b854b4a0b960b46084baa098b0549853b4a0b460a098b895a9748574b0549853b4a084baa098b895b095a784a97485749853b960b46084bab895a784b05495416490b960b46084bab8959754b054a05491439043435140519541) = box22839_14_gram96_run32 :=
  run_from_eq row22839Orientation.signs 32 22 0x85438451854185ba84baa5b9a5b4b8a4a584b854b4a0b960b46084baa098b0549853b4a0b460a098b895a9748574b0549853b4a084baa098b895b095a784a97485749853b960b46084bab895a784b05495416490b960b46084bab8959754b054a05491439043435140519541 box22839_14_gram96_run0_eq (box22839_14_gram96_run32_eq)

def box22839_14_gram96 : Tree 12 := .close 54 0x85438451854185ba84baa5b9a5b4b8a4a584b854b4a0b960b46084baa098b0549853b4a0b460a098b895a9748574b0549853b4a084baa098b895b095a784a97485749853b960b46084bab895a784b05495416490b960b46084bab8959754b054a05491439043435140519541
private theorem box22839_14_gram96_checked : box22839_14_gram96.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram95_left = true :=
  Tree.checkToFrom_close_eq box22839_14_gram96_run (by decide +kernel)

private def box22839_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram95_right.bind (run row22839Orientation.signs 32 0x85438451854185ba84baa5b9b895a5b4b8a4a584a97485749853b4a0b960b46084baa098b895a7848574b0549853604285719541b4a06490b960b46084baa098b895b09584757194a9749754b054a05498534253954391439043435140519541b960b460))).map Grid.toRows)
private def box22839_14_gram97_run0 : Option (Grid 12) := box22839_14_gram97_run0Rows.map Grid.ofRows
private theorem box22839_14_gram97_run0_eq : (box22839_14_gram95_right.bind (run row22839Orientation.signs 32 0x85438451854185ba84baa5b9b895a5b4b8a4a584a97485749853b4a0b960b46084baa098b895a7848574b0549853604285719541b4a06490b960b46084baa098b895b09584757194a9749754b054a05498534253954391439043435140519541b960b460)) = box22839_14_gram97_run0 := by decide +kernel

private def box22839_14_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram97_run0.bind (run row22839Orientation.signs 18 0x85438451854185ba84baa5b9b895a5b4b8a4a584a97485749853b4a0b960b46084baa098))).map Grid.toRows)
private def box22839_14_gram97_run32 : Option (Grid 12) := box22839_14_gram97_run32Rows.map Grid.ofRows
private theorem box22839_14_gram97_run32_eq : (box22839_14_gram97_run0.bind (run row22839Orientation.signs 18 0x85438451854185ba84baa5b9b895a5b4b8a4a584a97485749853b4a0b960b46084baa098)) = box22839_14_gram97_run32 := by decide +kernel

private theorem box22839_14_gram97_run : box22839_14_gram95_right.bind (run row22839Orientation.signs 50 0x85438451854185ba84baa5b9b895a5b4b8a4a584a97485749853b4a0b960b46084baa098b895a7848574b0549853604285719541b4a06490b960b46084baa098b895b09584757194a9749754b054a05498534253954391439043435140519541b960b460) = box22839_14_gram97_run32 :=
  run_from_eq row22839Orientation.signs 32 18 0x85438451854185ba84baa5b9b895a5b4b8a4a584a97485749853b4a0b960b46084baa098b895a7848574b0549853604285719541b4a06490b960b46084baa098b895b09584757194a9749754b054a05498534253954391439043435140519541b960b460 box22839_14_gram97_run0_eq (box22839_14_gram97_run32_eq)

def box22839_14_gram97 : Tree 12 := .close 50 0x85438451854185ba84baa5b9b895a5b4b8a4a584a97485749853b4a0b960b46084baa098b895a7848574b0549853604285719541b4a06490b960b46084baa098b895b09584757194a9749754b054a05498534253954391439043435140519541b960b460
private theorem box22839_14_gram97_checked : box22839_14_gram97.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram95_right = true :=
  Tree.checkToFrom_close_eq box22839_14_gram97_run (by decide +kernel)

def box22839_14_gram95 : Tree 12 := .split 46 0xa587a784b054b46084bab895b095b960b460b054b460b095b054b960b460b054985380538571b460b9a684757194b054b052954164903210b495b2959785954391439043605275327351435180514051853192313250215065405310 4 5 (134074125927526) box22839_14_gram96 box22839_14_gram97
private theorem box22839_14_gram95_checked : box22839_14_gram95.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram94_left = true :=
  Tree.checkToFrom_split_eq box22839_14_gram95_run box22839_14_gram95_left_eq box22839_14_gram95_right_eq box22839_14_gram96_checked box22839_14_gram97_checked

private def box22839_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram94_right.bind (run row22839Orientation.signs 32 0xa587b095a784b96084bab895b095b960b460b095b960b0959853805375328571b9603210b09584757194b9a69785b0542153b05275326490a6403210b495b295a095809398539253954390434351405121505310))).map Grid.toRows)
private def box22839_14_gram98_run0 : Option (Grid 12) := box22839_14_gram98_run0Rows.map Grid.ofRows
private theorem box22839_14_gram98_run0_eq : (box22839_14_gram94_right.bind (run row22839Orientation.signs 32 0xa587b095a784b96084bab895b095b960b460b095b960b0959853805375328571b9603210b09584757194b9a69785b0542153b05275326490a6403210b495b295a095809398539253954390434351405121505310)) = box22839_14_gram98_run0 := by decide +kernel

private def box22839_14_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram98_run0.bind (run row22839Orientation.signs 10 0xa587b095a784b96084bab895b095b960b460b095))).map Grid.toRows)
private def box22839_14_gram98_run32 : Option (Grid 12) := box22839_14_gram98_run32Rows.map Grid.ofRows
private theorem box22839_14_gram98_run32_eq : (box22839_14_gram98_run0.bind (run row22839Orientation.signs 10 0xa587b095a784b96084bab895b095b960b460b095)) = box22839_14_gram98_run32 := by decide +kernel

private theorem box22839_14_gram98_run : box22839_14_gram94_right.bind (run row22839Orientation.signs 42 0xa587b095a784b96084bab895b095b960b460b095b960b0959853805375328571b9603210b09584757194b9a69785b0542153b05275326490a6403210b495b295a095809398539253954390434351405121505310) = box22839_14_gram98_run32 :=
  run_from_eq row22839Orientation.signs 32 10 0xa587b095a784b96084bab895b095b960b460b095b960b0959853805375328571b9603210b09584757194b9a69785b0542153b05275326490a6403210b495b295a095809398539253954390434351405121505310 box22839_14_gram98_run0_eq (box22839_14_gram98_run32_eq)

private def box22839_14_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram98_run32 0 0 4 5 (134074125927526) false).map Grid.toRows)
private def box22839_14_gram98_left : Option (Grid 12) := box22839_14_gram98_leftRows.map Grid.ofRows
private theorem box22839_14_gram98_left_eq : splitChild? row22839Orientation.signs box22839_14_gram98_run32 0 0 4 5 (134074125927526) false = box22839_14_gram98_left := by decide +kernel

private def box22839_14_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram98_run32 0 0 4 5 (134074125927526) true).map Grid.toRows)
private def box22839_14_gram98_right : Option (Grid 12) := box22839_14_gram98_rightRows.map Grid.ofRows
private theorem box22839_14_gram98_right_eq : splitChild? row22839Orientation.signs box22839_14_gram98_run32 0 0 4 5 (134074125927526) true = box22839_14_gram98_right := by decide +kernel

private def box22839_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram98_left.bind (run row22839Orientation.signs 32 0x82538543824382718451854184bab89585749853b960b46084bab8958574b0546042b4a06490b960b46084baa098b895b095a974b054a054985342538053604285716490b960b46032407194a784b054425360426490b460324084bab895b495b095978584759754b0549853425395439043435140519541b960b460))).map Grid.toRows)
private def box22839_14_gram99_run0 : Option (Grid 12) := box22839_14_gram99_run0Rows.map Grid.ofRows
private theorem box22839_14_gram99_run0_eq : (box22839_14_gram98_left.bind (run row22839Orientation.signs 32 0x82538543824382718451854184bab89585749853b960b46084bab8958574b0546042b4a06490b960b46084baa098b895b095a974b054a054985342538053604285716490b960b46032407194a784b054425360426490b460324084bab895b495b095978584759754b0549853425395439043435140519541b960b460)) = box22839_14_gram99_run0 := by decide +kernel

private def box22839_14_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram99_run0.bind (run row22839Orientation.signs 30 0x82538543824382718451854184bab89585749853b960b46084bab8958574b0546042b4a06490b960b46084baa098b895b095a974b054a05498534253))).map Grid.toRows)
private def box22839_14_gram99_run32 : Option (Grid 12) := box22839_14_gram99_run32Rows.map Grid.ofRows
private theorem box22839_14_gram99_run32_eq : (box22839_14_gram99_run0.bind (run row22839Orientation.signs 30 0x82538543824382718451854184bab89585749853b960b46084bab8958574b0546042b4a06490b960b46084baa098b895b095a974b054a05498534253)) = box22839_14_gram99_run32 := by decide +kernel

private theorem box22839_14_gram99_run : box22839_14_gram98_left.bind (run row22839Orientation.signs 62 0x82538543824382718451854184bab89585749853b960b46084bab8958574b0546042b4a06490b960b46084baa098b895b095a974b054a054985342538053604285716490b960b46032407194a784b054425360426490b460324084bab895b495b095978584759754b0549853425395439043435140519541b960b460) = box22839_14_gram99_run32 :=
  run_from_eq row22839Orientation.signs 32 30 0x82538543824382718451854184bab89585749853b960b46084bab8958574b0546042b4a06490b960b46084baa098b895b095a974b054a054985342538053604285716490b960b46032407194a784b054425360426490b460324084bab895b495b095978584759754b0549853425395439043435140519541b960b460 box22839_14_gram99_run0_eq (box22839_14_gram99_run32_eq)

def box22839_14_gram99 : Tree 12 := .close 62 0x82538543824382718451854184bab89585749853b960b46084bab8958574b0546042b4a06490b960b46084baa098b895b095a974b054a054985342538053604285716490b960b46032407194a784b054425360426490b460324084bab895b495b095978584759754b0549853425395439043435140519541b960b460
private theorem box22839_14_gram99_checked : box22839_14_gram99.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram98_left = true :=
  Tree.checkToFrom_close_eq box22839_14_gram99_run (by decide +kernel)

private def box22839_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram98_right.bind (run row22839Orientation.signs 28 0x80438042827184bab8958574b960b46084bab895b0546042b4a06490b960b460a098b095a9749754a0549853425395439043435140519541))).map Grid.toRows)
private def box22839_14_gram100_run0 : Option (Grid 12) := box22839_14_gram100_run0Rows.map Grid.ofRows
private theorem box22839_14_gram100_run0_eq : (box22839_14_gram98_right.bind (run row22839Orientation.signs 28 0x80438042827184bab8958574b960b46084bab895b0546042b4a06490b960b460a098b095a9749754a0549853425395439043435140519541)) = box22839_14_gram100_run0 := by decide +kernel

private theorem box22839_14_gram100_run : box22839_14_gram98_right.bind (run row22839Orientation.signs 28 0x80438042827184bab8958574b960b46084bab895b0546042b4a06490b960b460a098b095a9749754a0549853425395439043435140519541) = box22839_14_gram100_run0 :=
  box22839_14_gram100_run0_eq

def box22839_14_gram100 : Tree 12 := .close 28 0x80438042827184bab8958574b960b46084bab895b0546042b4a06490b960b460a098b095a9749754a0549853425395439043435140519541
private theorem box22839_14_gram100_checked : box22839_14_gram100.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram98_right = true :=
  Tree.checkToFrom_close_eq box22839_14_gram100_run (by decide +kernel)

def box22839_14_gram98 : Tree 12 := .split 42 0xa587b095a784b96084bab895b095b960b460b095b960b0959853805375328571b9603210b09584757194b9a69785b0542153b05275326490a6403210b495b295a095809398539253954390434351405121505310 4 5 (134074125927526) box22839_14_gram99 box22839_14_gram100
private theorem box22839_14_gram98_checked : box22839_14_gram98.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram94_right = true :=
  Tree.checkToFrom_split_eq box22839_14_gram98_run box22839_14_gram98_left_eq box22839_14_gram98_right_eq box22839_14_gram99_checked box22839_14_gram100_checked

def box22839_14_gram94 : Tree 12 := .split 2 0x97549541 0 5 (201780181939121) box22839_14_gram95 box22839_14_gram98
private theorem box22839_14_gram94_checked : box22839_14_gram94.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram93_left = true :=
  Tree.checkToFrom_split_eq box22839_14_gram94_run box22839_14_gram94_left_eq box22839_14_gram94_right_eq box22839_14_gram95_checked box22839_14_gram98_checked

private def box22839_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram93_right.bind (run row22839Orientation.signs 32 0x659380936352857171946593a598b9a6b2959785a974b35475328571a640634092403240a798b495987571949541a041649097859754a154425391439043435140519541))).map Grid.toRows)
private def box22839_14_gram101_run0 : Option (Grid 12) := box22839_14_gram101_run0Rows.map Grid.ofRows
private theorem box22839_14_gram101_run0_eq : (box22839_14_gram93_right.bind (run row22839Orientation.signs 32 0x659380936352857171946593a598b9a6b2959785a974b35475328571a640634092403240a798b495987571949541a041649097859754a154425391439043435140519541)) = box22839_14_gram101_run0 := by decide +kernel

private def box22839_14_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram101_run0.bind (run row22839Orientation.signs 2 0x65938093))).map Grid.toRows)
private def box22839_14_gram101_run32 : Option (Grid 12) := box22839_14_gram101_run32Rows.map Grid.ofRows
private theorem box22839_14_gram101_run32_eq : (box22839_14_gram101_run0.bind (run row22839Orientation.signs 2 0x65938093)) = box22839_14_gram101_run32 := by decide +kernel

private theorem box22839_14_gram101_run : box22839_14_gram93_right.bind (run row22839Orientation.signs 34 0x659380936352857171946593a598b9a6b2959785a974b35475328571a640634092403240a798b495987571949541a041649097859754a154425391439043435140519541) = box22839_14_gram101_run32 :=
  run_from_eq row22839Orientation.signs 32 2 0x659380936352857171946593a598b9a6b2959785a974b35475328571a640634092403240a798b495987571949541a041649097859754a154425391439043435140519541 box22839_14_gram101_run0_eq (box22839_14_gram101_run32_eq)

private def box22839_14_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram101_run32 0 0 0 5 (201780181939121) false).map Grid.toRows)
private def box22839_14_gram101_left : Option (Grid 12) := box22839_14_gram101_leftRows.map Grid.ofRows
private theorem box22839_14_gram101_left_eq : splitChild? row22839Orientation.signs box22839_14_gram101_run32 0 0 0 5 (201780181939121) false = box22839_14_gram101_left := by decide +kernel

private def box22839_14_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram101_run32 0 0 0 5 (201780181939121) true).map Grid.toRows)
private def box22839_14_gram101_right : Option (Grid 12) := box22839_14_gram101_rightRows.map Grid.ofRows
private theorem box22839_14_gram101_right_eq : splitChild? row22839Orientation.signs box22839_14_gram101_run32 0 0 0 5 (201780181939121) true = box22839_14_gram101_right := by decide +kernel

private def box22839_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram101_left.bind (run row22839Orientation.signs 32 0x85438451854185ba84baa5b9b895a5b4b8a4a974857498538571b4a0b960b460a54084baa0b9a798a098b8957194b0549853805360528571b4a06490b960b4606540a098b095978584757194a97498536052753295416490b96065403210a798b0959785b054a05498538053954391439043b0526052735143514051853121505310))).map Grid.toRows)
private def box22839_14_gram102_run0 : Option (Grid 12) := box22839_14_gram102_run0Rows.map Grid.ofRows
private theorem box22839_14_gram102_run0_eq : (box22839_14_gram101_left.bind (run row22839Orientation.signs 32 0x85438451854185ba84baa5b9b895a5b4b8a4a974857498538571b4a0b960b460a54084baa0b9a798a098b8957194b0549853805360528571b4a06490b960b4606540a098b095978584757194a97498536052753295416490b96065403210a798b0959785b054a05498538053954391439043b0526052735143514051853121505310)) = box22839_14_gram102_run0 := by decide +kernel

private def box22839_14_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram102_run0.bind (run row22839Orientation.signs 32 0x85438451854185ba84baa5b9b895a5b4b8a4a974857498538571b4a0b960b460a54084baa0b9a798a098b8957194b0549853805360528571b4a06490b960b4606540))).map Grid.toRows)
private def box22839_14_gram102_run32 : Option (Grid 12) := box22839_14_gram102_run32Rows.map Grid.ofRows
private theorem box22839_14_gram102_run32_eq : (box22839_14_gram102_run0.bind (run row22839Orientation.signs 32 0x85438451854185ba84baa5b9b895a5b4b8a4a974857498538571b4a0b960b460a54084baa0b9a798a098b8957194b0549853805360528571b4a06490b960b4606540)) = box22839_14_gram102_run32 := by decide +kernel

private def box22839_14_gram102_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram102_run32.bind (run row22839Orientation.signs 1 0x8543))).map Grid.toRows)
private def box22839_14_gram102_run64 : Option (Grid 12) := box22839_14_gram102_run64Rows.map Grid.ofRows
private theorem box22839_14_gram102_run64_eq : (box22839_14_gram102_run32.bind (run row22839Orientation.signs 1 0x8543)) = box22839_14_gram102_run64 := by decide +kernel

private theorem box22839_14_gram102_run : box22839_14_gram101_left.bind (run row22839Orientation.signs 65 0x85438451854185ba84baa5b9b895a5b4b8a4a974857498538571b4a0b960b460a54084baa0b9a798a098b8957194b0549853805360528571b4a06490b960b4606540a098b095978584757194a97498536052753295416490b96065403210a798b0959785b054a05498538053954391439043b0526052735143514051853121505310) = box22839_14_gram102_run64 :=
  run_from_eq row22839Orientation.signs 32 33 0x85438451854185ba84baa5b9b895a5b4b8a4a974857498538571b4a0b960b460a54084baa0b9a798a098b8957194b0549853805360528571b4a06490b960b4606540a098b095978584757194a97498536052753295416490b96065403210a798b0959785b054a05498538053954391439043b0526052735143514051853121505310 box22839_14_gram102_run0_eq (run_from_eq row22839Orientation.signs 32 1 0x85438451854185ba84baa5b9b895a5b4b8a4a974857498538571b4a0b960b460a54084baa0b9a798a098b8957194b0549853805360528571b4a06490b960b4606540 box22839_14_gram102_run32_eq (box22839_14_gram102_run64_eq))

def box22839_14_gram102 : Tree 12 := .close 65 0x85438451854185ba84baa5b9b895a5b4b8a4a974857498538571b4a0b960b460a54084baa0b9a798a098b8957194b0549853805360528571b4a06490b960b4606540a098b095978584757194a97498536052753295416490b96065403210a798b0959785b054a05498538053954391439043b0526052735143514051853121505310
private theorem box22839_14_gram102_checked : box22839_14_gram102.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram101_left = true :=
  Tree.checkToFrom_close_eq box22839_14_gram102_run (by decide +kernel)

private def box22839_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram101_right.bind (run row22839Orientation.signs 32 0x538485438451854185ba84baa5b9b8a9b895b954a541b4a0b960b460a198a098b0959853954391439043604264904390b960b095a095b054425380539543b0439043605243514051325065405310))).map Grid.toRows)
private def box22839_14_gram103_run0 : Option (Grid 12) := box22839_14_gram103_run0Rows.map Grid.ofRows
private theorem box22839_14_gram103_run0_eq : (box22839_14_gram101_right.bind (run row22839Orientation.signs 32 0x538485438451854185ba84baa5b9b8a9b895b954a541b4a0b960b460a198a098b0959853954391439043604264904390b960b095a095b054425380539543b0439043605243514051325065405310)) = box22839_14_gram103_run0 := by decide +kernel

private def box22839_14_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram103_run0.bind (run row22839Orientation.signs 7 0x538485438451854185ba84baa5b9))).map Grid.toRows)
private def box22839_14_gram103_run32 : Option (Grid 12) := box22839_14_gram103_run32Rows.map Grid.ofRows
private theorem box22839_14_gram103_run32_eq : (box22839_14_gram103_run0.bind (run row22839Orientation.signs 7 0x538485438451854185ba84baa5b9)) = box22839_14_gram103_run32 := by decide +kernel

private theorem box22839_14_gram103_run : box22839_14_gram101_right.bind (run row22839Orientation.signs 39 0x538485438451854185ba84baa5b9b8a9b895b954a541b4a0b960b460a198a098b0959853954391439043604264904390b960b095a095b054425380539543b0439043605243514051325065405310) = box22839_14_gram103_run32 :=
  run_from_eq row22839Orientation.signs 32 7 0x538485438451854185ba84baa5b9b8a9b895b954a541b4a0b960b460a198a098b0959853954391439043604264904390b960b095a095b054425380539543b0439043605243514051325065405310 box22839_14_gram103_run0_eq (box22839_14_gram103_run32_eq)

def box22839_14_gram103 : Tree 12 := .close 39 0x538485438451854185ba84baa5b9b8a9b895b954a541b4a0b960b460a198a098b0959853954391439043604264904390b960b095a095b054425380539543b0439043605243514051325065405310
private theorem box22839_14_gram103_checked : box22839_14_gram103.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram101_right = true :=
  Tree.checkToFrom_close_eq box22839_14_gram103_run (by decide +kernel)

def box22839_14_gram101 : Tree 12 := .split 34 0x659380936352857171946593a598b9a6b2959785a974b35475328571a640634092403240a798b495987571949541a041649097859754a154425391439043435140519541 0 5 (201780181939121) box22839_14_gram102 box22839_14_gram103
private theorem box22839_14_gram101_checked : box22839_14_gram101.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram93_right = true :=
  Tree.checkToFrom_split_eq box22839_14_gram101_run box22839_14_gram101_left_eq box22839_14_gram101_right_eq box22839_14_gram102_checked box22839_14_gram103_checked

def box22839_14_gram93 : Tree 12 := .split 3 0x914343515310 4 5 (138527600399347) box22839_14_gram94 box22839_14_gram101
private theorem box22839_14_gram93_checked : box22839_14_gram93.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram85_right = true :=
  Tree.checkToFrom_split_eq box22839_14_gram93_run box22839_14_gram93_left_eq box22839_14_gram93_right_eq box22839_14_gram94_checked box22839_14_gram101_checked

def box22839_14_gram85 : Tree 12 := .split 0 0x0 0 5 (194230942135736) box22839_14_gram86 box22839_14_gram93
theorem box22839_14_gram85_checked : box22839_14_gram85.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram51_right = true :=
  Tree.checkToFrom_split_eq box22839_14_gram85_run box22839_14_gram85_left_eq box22839_14_gram85_right_eq box22839_14_gram86_checked box22839_14_gram93_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
