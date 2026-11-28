module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box12.Bounds

/-! # Gram checks for row 22839 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram51_right.bind (run row22839Orientation.signs 4 0x9754a15440519541))).map Grid.toRows)
private def box22839_12_gram75_run0 : Option (Grid 12) := box22839_12_gram75_run0Rows.map Grid.ofRows
private theorem box22839_12_gram75_run0_eq : (box22839_12_gram51_right.bind (run row22839Orientation.signs 4 0x9754a15440519541)) = box22839_12_gram75_run0 := by decide +kernel

private theorem box22839_12_gram75_run : box22839_12_gram51_right.bind (run row22839Orientation.signs 4 0x9754a15440519541) = box22839_12_gram75_run0 :=
  box22839_12_gram75_run0_eq

private def box22839_12_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram75_run0 0 0 0 5 (191504010354591) false).map Grid.toRows)
private def box22839_12_gram75_left : Option (Grid 12) := box22839_12_gram75_leftRows.map Grid.ofRows
private theorem box22839_12_gram75_left_eq : splitChild? row22839Orientation.signs box22839_12_gram75_run0 0 0 0 5 (191504010354591) false = box22839_12_gram75_left := by decide +kernel

private def box22839_12_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram75_run0 0 0 0 5 (191504010354591) true).map Grid.toRows)
private def box22839_12_gram75_right : Option (Grid 12) := box22839_12_gram75_rightRows.map Grid.ofRows
private theorem box22839_12_gram75_right_eq : splitChild? row22839Orientation.signs box22839_12_gram75_run0 0 0 0 5 (191504010354591) true = box22839_12_gram75_right := by decide +kernel

private def box22839_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram75_left.bind (run row22839Orientation.signs 18 0xa58775323210a798a0416490985391436052735143518051405185312150954065405310))).map Grid.toRows)
private def box22839_12_gram76_run0 : Option (Grid 12) := box22839_12_gram76_run0Rows.map Grid.ofRows
private theorem box22839_12_gram76_run0_eq : (box22839_12_gram75_left.bind (run row22839Orientation.signs 18 0xa58775323210a798a0416490985391436052735143518051405185312150954065405310)) = box22839_12_gram76_run0 := by decide +kernel

private theorem box22839_12_gram76_run : box22839_12_gram75_left.bind (run row22839Orientation.signs 18 0xa58775323210a798a0416490985391436052735143518051405185312150954065405310) = box22839_12_gram76_run0 :=
  box22839_12_gram76_run0_eq

private def box22839_12_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram76_run0 0 0 4 5 (143119523360819) false).map Grid.toRows)
private def box22839_12_gram76_left : Option (Grid 12) := box22839_12_gram76_leftRows.map Grid.ofRows
private theorem box22839_12_gram76_left_eq : splitChild? row22839Orientation.signs box22839_12_gram76_run0 0 0 4 5 (143119523360819) false = box22839_12_gram76_left := by decide +kernel

private def box22839_12_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram76_run0 0 0 4 5 (143119523360819) true).map Grid.toRows)
private def box22839_12_gram76_right : Option (Grid 12) := box22839_12_gram76_rightRows.map Grid.ofRows
private theorem box22839_12_gram76_right_eq : splitChild? row22839Orientation.signs box22839_12_gram76_run0 0 0 4 5 (143119523360819) true = box22839_12_gram76_right := by decide +kernel

private def box22839_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram76_left.bind (run row22839Orientation.signs 4 0xb051b154b460b9a6))).map Grid.toRows)
private def box22839_12_gram77_run0 : Option (Grid 12) := box22839_12_gram77_run0Rows.map Grid.ofRows
private theorem box22839_12_gram77_run0_eq : (box22839_12_gram76_left.bind (run row22839Orientation.signs 4 0xb051b154b460b9a6)) = box22839_12_gram77_run0 := by decide +kernel

private theorem box22839_12_gram77_run : box22839_12_gram76_left.bind (run row22839Orientation.signs 4 0xb051b154b460b9a6) = box22839_12_gram77_run0 :=
  box22839_12_gram77_run0_eq

private def box22839_12_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram77_run0 0 0 0 5 (182960740567566) false).map Grid.toRows)
private def box22839_12_gram77_left : Option (Grid 12) := box22839_12_gram77_leftRows.map Grid.ofRows
private theorem box22839_12_gram77_left_eq : splitChild? row22839Orientation.signs box22839_12_gram77_run0 0 0 0 5 (182960740567566) false = box22839_12_gram77_left := by decide +kernel

private def box22839_12_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram77_run0 0 0 0 5 (182960740567566) true).map Grid.toRows)
private def box22839_12_gram77_right : Option (Grid 12) := box22839_12_gram77_rightRows.map Grid.ofRows
private theorem box22839_12_gram77_right_eq : splitChild? row22839Orientation.signs box22839_12_gram77_run0 0 0 0 5 (182960740567566) true = box22839_12_gram77_right := by decide +kernel

private def box22839_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram77_left.bind (run row22839Orientation.signs 32 0xb0a4a0848053b46084baa098b895b8a4b054a054857398536490b960b46095408430a58773858475b0548053a7436052753273514351b05140518531b4605310))).map Grid.toRows)
private def box22839_12_gram78_run0 : Option (Grid 12) := box22839_12_gram78_run0Rows.map Grid.ofRows
private theorem box22839_12_gram78_run0_eq : (box22839_12_gram77_left.bind (run row22839Orientation.signs 32 0xb0a4a0848053b46084baa098b895b8a4b054a054857398536490b960b46095408430a58773858475b0548053a7436052753273514351b05140518531b4605310)) = box22839_12_gram78_run0 := by decide +kernel

private theorem box22839_12_gram78_run : box22839_12_gram77_left.bind (run row22839Orientation.signs 32 0xb0a4a0848053b46084baa098b895b8a4b054a054857398536490b960b46095408430a58773858475b0548053a7436052753273514351b05140518531b4605310) = box22839_12_gram78_run0 :=
  box22839_12_gram78_run0_eq

def box22839_12_gram78 : Tree 12 := .close 32 0xb0a4a0848053b46084baa098b895b8a4b054a054857398536490b960b46095408430a58773858475b0548053a7436052753273514351b05140518531b4605310
private theorem box22839_12_gram78_checked : box22839_12_gram78.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram77_left = true :=
  Tree.checkToFrom_close_eq box22839_12_gram78_run (by decide +kernel)

private def box22839_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram77_right.bind (run row22839Orientation.signs 32 0x8543854184bab895b8a48574b960b46084bab895b05498538571b960b46084757194b0549753b05295416490b460b295954391439043735143514051853192313250215095405310))).map Grid.toRows)
private def box22839_12_gram79_run0 : Option (Grid 12) := box22839_12_gram79_run0Rows.map Grid.ofRows
private theorem box22839_12_gram79_run0_eq : (box22839_12_gram77_right.bind (run row22839Orientation.signs 32 0x8543854184bab895b8a48574b960b46084bab895b05498538571b960b46084757194b0549753b05295416490b460b295954391439043735143514051853192313250215095405310)) = box22839_12_gram79_run0 := by decide +kernel

private def box22839_12_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram79_run0.bind (run row22839Orientation.signs 4 0x8543854184bab895))).map Grid.toRows)
private def box22839_12_gram79_run32 : Option (Grid 12) := box22839_12_gram79_run32Rows.map Grid.ofRows
private theorem box22839_12_gram79_run32_eq : (box22839_12_gram79_run0.bind (run row22839Orientation.signs 4 0x8543854184bab895)) = box22839_12_gram79_run32 := by decide +kernel

private theorem box22839_12_gram79_run : box22839_12_gram77_right.bind (run row22839Orientation.signs 36 0x8543854184bab895b8a48574b960b46084bab895b05498538571b960b46084757194b0549753b05295416490b460b295954391439043735143514051853192313250215095405310) = box22839_12_gram79_run32 :=
  run_from_eq row22839Orientation.signs 32 4 0x8543854184bab895b8a48574b960b46084bab895b05498538571b960b46084757194b0549753b05295416490b460b295954391439043735143514051853192313250215095405310 box22839_12_gram79_run0_eq (box22839_12_gram79_run32_eq)

def box22839_12_gram79 : Tree 12 := .close 36 0x8543854184bab895b8a48574b960b46084bab895b05498538571b960b46084757194b0549753b05295416490b460b295954391439043735143514051853192313250215095405310
private theorem box22839_12_gram79_checked : box22839_12_gram79.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram77_right = true :=
  Tree.checkToFrom_close_eq box22839_12_gram79_run (by decide +kernel)

def box22839_12_gram77 : Tree 12 := .split 4 0xb051b154b460b9a6 0 5 (182960740567566) box22839_12_gram78 box22839_12_gram79
private theorem box22839_12_gram77_checked : box22839_12_gram77.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram76_left = true :=
  Tree.checkToFrom_split_eq box22839_12_gram77_run box22839_12_gram77_left_eq box22839_12_gram77_right_eq box22839_12_gram78_checked box22839_12_gram79_checked

private def box22839_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram76_right.bind (run row22839Orientation.signs 32 0xb8a4b8548541b4a0b46084bab895b0a4b054b960b4608475b0a4b054b460a098a974b0548053b052a051b460a798a198a587b9a6b29597859875a974b05275328571954092403240a798b29571949754a05498539753925342534351405195419540))).map Grid.toRows)
private def box22839_12_gram80_run0 : Option (Grid 12) := box22839_12_gram80_run0Rows.map Grid.ofRows
private theorem box22839_12_gram80_run0_eq : (box22839_12_gram76_right.bind (run row22839Orientation.signs 32 0xb8a4b8548541b4a0b46084bab895b0a4b054b960b4608475b0a4b054b460a098a974b0548053b052a051b460a798a198a587b9a6b29597859875a974b05275328571954092403240a798b29571949754a05498539753925342534351405195419540)) = box22839_12_gram80_run0 := by decide +kernel

private def box22839_12_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram80_run0.bind (run row22839Orientation.signs 17 0xb8a4b8548541b4a0b46084bab895b0a4b054b960b4608475b0a4b054b460a098a974))).map Grid.toRows)
private def box22839_12_gram80_run32 : Option (Grid 12) := box22839_12_gram80_run32Rows.map Grid.ofRows
private theorem box22839_12_gram80_run32_eq : (box22839_12_gram80_run0.bind (run row22839Orientation.signs 17 0xb8a4b8548541b4a0b46084bab895b0a4b054b960b4608475b0a4b054b460a098a974)) = box22839_12_gram80_run32 := by decide +kernel

private theorem box22839_12_gram80_run : box22839_12_gram76_right.bind (run row22839Orientation.signs 49 0xb8a4b8548541b4a0b46084bab895b0a4b054b960b4608475b0a4b054b460a098a974b0548053b052a051b460a798a198a587b9a6b29597859875a974b05275328571954092403240a798b29571949754a05498539753925342534351405195419540) = box22839_12_gram80_run32 :=
  run_from_eq row22839Orientation.signs 32 17 0xb8a4b8548541b4a0b46084bab895b0a4b054b960b4608475b0a4b054b460a098a974b0548053b052a051b460a798a198a587b9a6b29597859875a974b05275328571954092403240a798b29571949754a05498539753925342534351405195419540 box22839_12_gram80_run0_eq (box22839_12_gram80_run32_eq)

def box22839_12_gram80 : Tree 12 := .close 49 0xb8a4b8548541b4a0b46084bab895b0a4b054b960b4608475b0a4b054b460a098a974b0548053b052a051b460a798a198a587b9a6b29597859875a974b05275328571954092403240a798b29571949754a05498539753925342534351405195419540
private theorem box22839_12_gram80_checked : box22839_12_gram80.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram76_right = true :=
  Tree.checkToFrom_close_eq box22839_12_gram80_run (by decide +kernel)

def box22839_12_gram76 : Tree 12 := .split 18 0xa58775323210a798a0416490985391436052735143518051405185312150954065405310 4 5 (143119523360819) box22839_12_gram77 box22839_12_gram80
private theorem box22839_12_gram76_checked : box22839_12_gram76.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram75_left = true :=
  Tree.checkToFrom_split_eq box22839_12_gram76_run box22839_12_gram76_left_eq box22839_12_gram76_right_eq box22839_12_gram77_checked box22839_12_gram80_checked

private def box22839_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram75_right.bind (run row22839Orientation.signs 3 0x914343515310))).map Grid.toRows)
private def box22839_12_gram81_run0 : Option (Grid 12) := box22839_12_gram81_run0Rows.map Grid.ofRows
private theorem box22839_12_gram81_run0_eq : (box22839_12_gram75_right.bind (run row22839Orientation.signs 3 0x914343515310)) = box22839_12_gram81_run0 := by decide +kernel

private theorem box22839_12_gram81_run : box22839_12_gram75_right.bind (run row22839Orientation.signs 3 0x914343515310) = box22839_12_gram81_run0 :=
  box22839_12_gram81_run0_eq

private def box22839_12_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram81_run0 0 0 4 5 (143119523360819) false).map Grid.toRows)
private def box22839_12_gram81_left : Option (Grid 12) := box22839_12_gram81_leftRows.map Grid.ofRows
private theorem box22839_12_gram81_left_eq : splitChild? row22839Orientation.signs box22839_12_gram81_run0 0 0 4 5 (143119523360819) false = box22839_12_gram81_left := by decide +kernel

private def box22839_12_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram81_run0 0 0 4 5 (143119523360819) true).map Grid.toRows)
private def box22839_12_gram81_right : Option (Grid 12) := box22839_12_gram81_rightRows.map Grid.ofRows
private theorem box22839_12_gram81_right_eq : splitChild? row22839Orientation.signs box22839_12_gram81_run0 0 0 4 5 (143119523360819) true = box22839_12_gram81_right := by decide +kernel

private def box22839_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram81_left.bind (run row22839Orientation.signs 7 0xb9a6a640a0419754a15440519541))).map Grid.toRows)
private def box22839_12_gram82_run0 : Option (Grid 12) := box22839_12_gram82_run0Rows.map Grid.ofRows
private theorem box22839_12_gram82_run0_eq : (box22839_12_gram81_left.bind (run row22839Orientation.signs 7 0xb9a6a640a0419754a15440519541)) = box22839_12_gram82_run0 := by decide +kernel

private theorem box22839_12_gram82_run : box22839_12_gram81_left.bind (run row22839Orientation.signs 7 0xb9a6a640a0419754a15440519541) = box22839_12_gram82_run0 :=
  box22839_12_gram82_run0_eq

private def box22839_12_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram82_run0 0 0 0 5 (200047280141615) false).map Grid.toRows)
private def box22839_12_gram82_left : Option (Grid 12) := box22839_12_gram82_leftRows.map Grid.ofRows
private theorem box22839_12_gram82_left_eq : splitChild? row22839Orientation.signs box22839_12_gram82_run0 0 0 0 5 (200047280141615) false = box22839_12_gram82_left := by decide +kernel

private def box22839_12_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram82_run0 0 0 0 5 (200047280141615) true).map Grid.toRows)
private def box22839_12_gram82_right : Option (Grid 12) := box22839_12_gram82_rightRows.map Grid.ofRows
private theorem box22839_12_gram82_right_eq : splitChild? row22839Orientation.signs box22839_12_gram82_run0 0 0 0 5 (200047280141615) true = box22839_12_gram82_right := by decide +kernel

private def box22839_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram82_left.bind (run row22839Orientation.signs 32 0x42838253854382438451854184bab89585748541b960b46084bab895b054985385718271b960b460b0957194b054b960b460b0959785b054b052954164903210b495b2959253425395439143904360524351405185313250215065405310))).map Grid.toRows)
private def box22839_12_gram83_run0 : Option (Grid 12) := box22839_12_gram83_run0Rows.map Grid.ofRows
private theorem box22839_12_gram83_run0_eq : (box22839_12_gram82_left.bind (run row22839Orientation.signs 32 0x42838253854382438451854184bab89585748541b960b46084bab895b054985385718271b960b460b0957194b054b960b460b0959785b054b052954164903210b495b2959253425395439143904360524351405185313250215065405310)) = box22839_12_gram83_run0 := by decide +kernel

private def box22839_12_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram83_run0.bind (run row22839Orientation.signs 15 0x42838253854382438451854184bab89585748541b960b46084bab895b054))).map Grid.toRows)
private def box22839_12_gram83_run32 : Option (Grid 12) := box22839_12_gram83_run32Rows.map Grid.ofRows
private theorem box22839_12_gram83_run32_eq : (box22839_12_gram83_run0.bind (run row22839Orientation.signs 15 0x42838253854382438451854184bab89585748541b960b46084bab895b054)) = box22839_12_gram83_run32 := by decide +kernel

private theorem box22839_12_gram83_run : box22839_12_gram82_left.bind (run row22839Orientation.signs 47 0x42838253854382438451854184bab89585748541b960b46084bab895b054985385718271b960b460b0957194b054b960b460b0959785b054b052954164903210b495b2959253425395439143904360524351405185313250215065405310) = box22839_12_gram83_run32 :=
  run_from_eq row22839Orientation.signs 32 15 0x42838253854382438451854184bab89585748541b960b46084bab895b054985385718271b960b460b0957194b054b960b460b0959785b054b052954164903210b495b2959253425395439143904360524351405185313250215065405310 box22839_12_gram83_run0_eq (box22839_12_gram83_run32_eq)

def box22839_12_gram83 : Tree 12 := .close 47 0x42838253854382438451854184bab89585748541b960b46084bab895b054985385718271b960b460b0957194b054b960b460b0959785b054b052954164903210b495b2959253425395439143904360524351405185313250215065405310
private theorem box22839_12_gram83_checked : box22839_12_gram83.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram82_left = true :=
  Tree.checkToFrom_close_eq box22839_12_gram83_run (by decide +kernel)

private def box22839_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram82_right.bind (run row22839Orientation.signs 32 0x85438451854184bab8958574b960b46084bab895b0959853604285716490b960b460b0957194b0544253b052604264903240b495b295978592534253954390434351405132505310))).map Grid.toRows)
private def box22839_12_gram84_run0 : Option (Grid 12) := box22839_12_gram84_run0Rows.map Grid.ofRows
private theorem box22839_12_gram84_run0_eq : (box22839_12_gram82_right.bind (run row22839Orientation.signs 32 0x85438451854184bab8958574b960b46084bab895b0959853604285716490b960b460b0957194b0544253b052604264903240b495b295978592534253954390434351405132505310)) = box22839_12_gram84_run0 := by decide +kernel

private def box22839_12_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram84_run0.bind (run row22839Orientation.signs 4 0x85438451854184ba))).map Grid.toRows)
private def box22839_12_gram84_run32 : Option (Grid 12) := box22839_12_gram84_run32Rows.map Grid.ofRows
private theorem box22839_12_gram84_run32_eq : (box22839_12_gram84_run0.bind (run row22839Orientation.signs 4 0x85438451854184ba)) = box22839_12_gram84_run32 := by decide +kernel

private theorem box22839_12_gram84_run : box22839_12_gram82_right.bind (run row22839Orientation.signs 36 0x85438451854184bab8958574b960b46084bab895b0959853604285716490b960b460b0957194b0544253b052604264903240b495b295978592534253954390434351405132505310) = box22839_12_gram84_run32 :=
  run_from_eq row22839Orientation.signs 32 4 0x85438451854184bab8958574b960b46084bab895b0959853604285716490b960b460b0957194b0544253b052604264903240b495b295978592534253954390434351405132505310 box22839_12_gram84_run0_eq (box22839_12_gram84_run32_eq)

def box22839_12_gram84 : Tree 12 := .close 36 0x85438451854184bab8958574b960b46084bab895b0959853604285716490b960b460b0957194b0544253b052604264903240b495b295978592534253954390434351405132505310
private theorem box22839_12_gram84_checked : box22839_12_gram84.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram82_right = true :=
  Tree.checkToFrom_close_eq box22839_12_gram84_run (by decide +kernel)

def box22839_12_gram82 : Tree 12 := .split 7 0xb9a6a640a0419754a15440519541 0 5 (200047280141615) box22839_12_gram83 box22839_12_gram84
private theorem box22839_12_gram82_checked : box22839_12_gram82.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram81_left = true :=
  Tree.checkToFrom_split_eq box22839_12_gram82_run box22839_12_gram82_left_eq box22839_12_gram82_right_eq box22839_12_gram83_checked box22839_12_gram84_checked

private def box22839_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram81_right.bind (run row22839Orientation.signs 32 0x6490b9a660426490a640604285716490425360423240a098b495b29598757194a974b354a0548093a083925342539043a5419541a041649043903240a798a398a198b4954395978598759754a354a154809398534253954391439043435140519541))).map Grid.toRows)
private def box22839_12_gram85_run0 : Option (Grid 12) := box22839_12_gram85_run0Rows.map Grid.ofRows
private theorem box22839_12_gram85_run0_eq : (box22839_12_gram81_right.bind (run row22839Orientation.signs 32 0x6490b9a660426490a640604285716490425360423240a098b495b29598757194a974b354a0548093a083925342539043a5419541a041649043903240a798a398a198b4954395978598759754a354a154809398534253954391439043435140519541)) = box22839_12_gram85_run0 := by decide +kernel

private def box22839_12_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram85_run0.bind (run row22839Orientation.signs 17 0x6490b9a660426490a640604285716490425360423240a098b495b29598757194a974))).map Grid.toRows)
private def box22839_12_gram85_run32 : Option (Grid 12) := box22839_12_gram85_run32Rows.map Grid.ofRows
private theorem box22839_12_gram85_run32_eq : (box22839_12_gram85_run0.bind (run row22839Orientation.signs 17 0x6490b9a660426490a640604285716490425360423240a098b495b29598757194a974)) = box22839_12_gram85_run32 := by decide +kernel

private theorem box22839_12_gram85_run : box22839_12_gram81_right.bind (run row22839Orientation.signs 49 0x6490b9a660426490a640604285716490425360423240a098b495b29598757194a974b354a0548093a083925342539043a5419541a041649043903240a798a398a198b4954395978598759754a354a154809398534253954391439043435140519541) = box22839_12_gram85_run32 :=
  run_from_eq row22839Orientation.signs 32 17 0x6490b9a660426490a640604285716490425360423240a098b495b29598757194a974b354a0548093a083925342539043a5419541a041649043903240a798a398a198b4954395978598759754a354a154809398534253954391439043435140519541 box22839_12_gram85_run0_eq (box22839_12_gram85_run32_eq)

private def box22839_12_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram85_run32 0 0 0 5 (200047280141615) false).map Grid.toRows)
private def box22839_12_gram85_left : Option (Grid 12) := box22839_12_gram85_leftRows.map Grid.ofRows
private theorem box22839_12_gram85_left_eq : splitChild? row22839Orientation.signs box22839_12_gram85_run32 0 0 0 5 (200047280141615) false = box22839_12_gram85_left := by decide +kernel

private def box22839_12_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram85_run32 0 0 0 5 (200047280141615) true).map Grid.toRows)
private def box22839_12_gram85_right : Option (Grid 12) := box22839_12_gram85_rightRows.map Grid.ofRows
private theorem box22839_12_gram85_right_eq : splitChild? row22839Orientation.signs box22839_12_gram85_run32 0 0 0 5 (200047280141615) true = box22839_12_gram85_right := by decide +kernel

private def box22839_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram85_left.bind (run row22839Orientation.signs 32 0xb8a4b8548541b4a0b46084baa098b895b09598758475b0a4a974954390436042753264904390b960b4603210a798a098b09597859875b0544253805395439043b05260427532735143514051853121505310))).map Grid.toRows)
private def box22839_12_gram86_run0 : Option (Grid 12) := box22839_12_gram86_run0Rows.map Grid.ofRows
private theorem box22839_12_gram86_run0_eq : (box22839_12_gram85_left.bind (run row22839Orientation.signs 32 0xb8a4b8548541b4a0b46084baa098b895b09598758475b0a4a974954390436042753264904390b960b4603210a798a098b09597859875b0544253805395439043b05260427532735143514051853121505310)) = box22839_12_gram86_run0 := by decide +kernel

private def box22839_12_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram86_run0.bind (run row22839Orientation.signs 9 0xb8a4b8548541b4a0b46084baa098b895b095))).map Grid.toRows)
private def box22839_12_gram86_run32 : Option (Grid 12) := box22839_12_gram86_run32Rows.map Grid.ofRows
private theorem box22839_12_gram86_run32_eq : (box22839_12_gram86_run0.bind (run row22839Orientation.signs 9 0xb8a4b8548541b4a0b46084baa098b895b095)) = box22839_12_gram86_run32 := by decide +kernel

private theorem box22839_12_gram86_run : box22839_12_gram85_left.bind (run row22839Orientation.signs 41 0xb8a4b8548541b4a0b46084baa098b895b09598758475b0a4a974954390436042753264904390b960b4603210a798a098b09597859875b0544253805395439043b05260427532735143514051853121505310) = box22839_12_gram86_run32 :=
  run_from_eq row22839Orientation.signs 32 9 0xb8a4b8548541b4a0b46084baa098b895b09598758475b0a4a974954390436042753264904390b960b4603210a798a098b09597859875b0544253805395439043b05260427532735143514051853121505310 box22839_12_gram86_run0_eq (box22839_12_gram86_run32_eq)

def box22839_12_gram86 : Tree 12 := .close 41 0xb8a4b8548541b4a0b46084baa098b895b09598758475b0a4a974954390436042753264904390b960b4603210a798a098b09597859875b0544253805395439043b05260427532735143514051853121505310
private theorem box22839_12_gram86_checked : box22839_12_gram86.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram85_left = true :=
  Tree.checkToFrom_close_eq box22839_12_gram86_run (by decide +kernel)

private def box22839_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram85_right.bind (run row22839Orientation.signs 32 0xb4a0b490b96060baa098a0b6a6b5b095a5b4b0a4b954659398539543904363426042a541b4a064904390b960b460a640a198a098b095b054409398534253805395439143b0439043435140515310))).map Grid.toRows)
private def box22839_12_gram87_run0 : Option (Grid 12) := box22839_12_gram87_run0Rows.map Grid.ofRows
private theorem box22839_12_gram87_run0_eq : (box22839_12_gram85_right.bind (run row22839Orientation.signs 32 0xb4a0b490b96060baa098a0b6a6b5b095a5b4b0a4b954659398539543904363426042a541b4a064904390b960b460a640a198a098b095b054409398534253805395439143b0439043435140515310)) = box22839_12_gram87_run0 := by decide +kernel

private def box22839_12_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram87_run0.bind (run row22839Orientation.signs 7 0xb4a0b490b96060baa098a0b6a6b5))).map Grid.toRows)
private def box22839_12_gram87_run32 : Option (Grid 12) := box22839_12_gram87_run32Rows.map Grid.ofRows
private theorem box22839_12_gram87_run32_eq : (box22839_12_gram87_run0.bind (run row22839Orientation.signs 7 0xb4a0b490b96060baa098a0b6a6b5)) = box22839_12_gram87_run32 := by decide +kernel

private theorem box22839_12_gram87_run : box22839_12_gram85_right.bind (run row22839Orientation.signs 39 0xb4a0b490b96060baa098a0b6a6b5b095a5b4b0a4b954659398539543904363426042a541b4a064904390b960b460a640a198a098b095b054409398534253805395439143b0439043435140515310) = box22839_12_gram87_run32 :=
  run_from_eq row22839Orientation.signs 32 7 0xb4a0b490b96060baa098a0b6a6b5b095a5b4b0a4b954659398539543904363426042a541b4a064904390b960b460a640a198a098b095b054409398534253805395439143b0439043435140515310 box22839_12_gram87_run0_eq (box22839_12_gram87_run32_eq)

def box22839_12_gram87 : Tree 12 := .close 39 0xb4a0b490b96060baa098a0b6a6b5b095a5b4b0a4b954659398539543904363426042a541b4a064904390b960b460a640a198a098b095b054409398534253805395439143b0439043435140515310
private theorem box22839_12_gram87_checked : box22839_12_gram87.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram85_right = true :=
  Tree.checkToFrom_close_eq box22839_12_gram87_run (by decide +kernel)

def box22839_12_gram85 : Tree 12 := .split 49 0x6490b9a660426490a640604285716490425360423240a098b495b29598757194a974b354a0548093a083925342539043a5419541a041649043903240a798a398a198b4954395978598759754a354a154809398534253954391439043435140519541 0 5 (200047280141615) box22839_12_gram86 box22839_12_gram87
private theorem box22839_12_gram85_checked : box22839_12_gram85.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram81_right = true :=
  Tree.checkToFrom_split_eq box22839_12_gram85_run box22839_12_gram85_left_eq box22839_12_gram85_right_eq box22839_12_gram86_checked box22839_12_gram87_checked

def box22839_12_gram81 : Tree 12 := .split 3 0x914343515310 4 5 (143119523360819) box22839_12_gram82 box22839_12_gram85
private theorem box22839_12_gram81_checked : box22839_12_gram81.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram75_right = true :=
  Tree.checkToFrom_split_eq box22839_12_gram81_run box22839_12_gram81_left_eq box22839_12_gram81_right_eq box22839_12_gram82_checked box22839_12_gram85_checked

def box22839_12_gram75 : Tree 12 := .split 4 0x9754a15440519541 0 5 (191504010354591) box22839_12_gram76 box22839_12_gram81
theorem box22839_12_gram75_checked : box22839_12_gram75.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram51_right = true :=
  Tree.checkToFrom_split_eq box22839_12_gram75_run box22839_12_gram75_left_eq box22839_12_gram75_right_eq box22839_12_gram76_checked box22839_12_gram81_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
