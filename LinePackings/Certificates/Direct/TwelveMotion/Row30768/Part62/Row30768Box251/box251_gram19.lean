module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box251.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box251.Bounds

/-! # Motion replay on coherence interval 251
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box251_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram18_left.bind (run (encodedSigns sides) 2 0xa9539853))).map Grid.toRows)
private def box251_gram19_run0 : Option (Grid 12) := box251_gram19_run0Rows.map Grid.ofRows
private theorem box251_gram19_run0_eq : (box251_gram18_left.bind (run (encodedSigns sides) 2 0xa9539853)) = box251_gram19_run0 := by decide +kernel

private theorem box251_gram19_run : box251_gram18_left.bind (run (encodedSigns sides) 2 0xa9539853) = box251_gram19_run0 :=
  box251_gram19_run0_eq

private def box251_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram19_run0 0 0 1 3 (32923148754958) false).map Grid.toRows)
private def box251_gram19_left : Option (Grid 12) := box251_gram19_leftRows.map Grid.ofRows
private theorem box251_gram19_left_eq : splitChild? (encodedSigns sides) box251_gram19_run0 0 0 1 3 (32923148754958) false = box251_gram19_left := by decide +kernel

private def box251_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram19_run0 0 0 1 3 (32923148754958) true).map Grid.toRows)
private def box251_gram19_right : Option (Grid 12) := box251_gram19_rightRows.map Grid.ofRows
private theorem box251_gram19_right_eq : splitChild? (encodedSigns sides) box251_gram19_run0 0 0 1 3 (32923148754958) true = box251_gram19_right := by decide +kernel

private def box251_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram19_left.bind (run (encodedSigns sides) 3 0x743171307310))).map Grid.toRows)
private def box251_gram20_run0 : Option (Grid 12) := box251_gram20_run0Rows.map Grid.ofRows
private theorem box251_gram20_run0_eq : (box251_gram19_left.bind (run (encodedSigns sides) 3 0x743171307310)) = box251_gram20_run0 := by decide +kernel

private theorem box251_gram20_run : box251_gram19_left.bind (run (encodedSigns sides) 3 0x743171307310) = box251_gram20_run0 :=
  box251_gram20_run0_eq

def box251_gram20 : Tree 12 := .close 3 0x743171307310
private theorem box251_gram20_checked : box251_gram20.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram19_left = true :=
  Tree.checkToFrom_close_eq box251_gram20_run (by decide +kernel)

private def box251_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram19_right.bind (run (encodedSigns sides) 32 0xb451873176318431803197b0b890b5907590b250a1307310a6b892a852a84297b0a581959485a57492642154a893918384316431b031803197b0b590a930a730a23092a84297b186b0a5819594856394a5743264a89391832183908371437082867270629681b38173816381b8715041873176317531653184316431b0318031603197b0b890b5903250a930a730a230731060b992a84097b186b0a5819594856394a5743264a1539153a053714370828672706273816381b871b37143517631753184316431b031803160315031403197b0b890b590a2303210))).map Grid.toRows)
private def box251_gram21_run0 : Option (Grid 12) := box251_gram21_run0Rows.map Grid.ofRows
private theorem box251_gram21_run0_eq : (box251_gram19_right.bind (run (encodedSigns sides) 32 0xb451873176318431803197b0b890b5907590b250a1307310a6b892a852a84297b0a581959485a57492642154a893918384316431b031803197b0b590a930a730a23092a84297b186b0a5819594856394a5743264a89391832183908371437082867270629681b38173816381b8715041873176317531653184316431b0318031603197b0b890b5903250a930a730a230731060b992a84097b186b0a5819594856394a5743264a1539153a053714370828672706273816381b871b37143517631753184316431b031803160315031403197b0b890b590a2303210)) = box251_gram21_run0 := by decide +kernel

private def box251_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram21_run0.bind (run (encodedSigns sides) 32 0xb451873176318431803197b0b890b5907590b250a1307310a6b892a852a84297b0a581959485a57492642154a893918384316431b031803197b0b590a930a730a23092a84297b186b0a5819594856394a5743264a89391832183908371437082867270629681b38173816381b8715041873176317531653184316431b0318031603197b0b890b5903250a930a730a230731060b992a84097b186))).map Grid.toRows)
private def box251_gram21_run32 : Option (Grid 12) := box251_gram21_run32Rows.map Grid.ofRows
private theorem box251_gram21_run32_eq : (box251_gram21_run0.bind (run (encodedSigns sides) 32 0xb451873176318431803197b0b890b5907590b250a1307310a6b892a852a84297b0a581959485a57492642154a893918384316431b031803197b0b590a930a730a23092a84297b186b0a5819594856394a5743264a89391832183908371437082867270629681b38173816381b8715041873176317531653184316431b0318031603197b0b890b5903250a930a730a230731060b992a84097b186)) = box251_gram21_run32 := by decide +kernel

private def box251_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram21_run32.bind (run (encodedSigns sides) 32 0xb451873176318431803197b0b890b5907590b250a1307310a6b892a852a84297b0a581959485a57492642154a893918384316431b031803197b0b590a930a730a23092a84297b186b0a5819594856394a5743264a89391832183))).map Grid.toRows)
private def box251_gram21_run64 : Option (Grid 12) := box251_gram21_run64Rows.map Grid.ofRows
private theorem box251_gram21_run64_eq : (box251_gram21_run32.bind (run (encodedSigns sides) 32 0xb451873176318431803197b0b890b5907590b250a1307310a6b892a852a84297b0a581959485a57492642154a893918384316431b031803197b0b590a930a730a23092a84297b186b0a5819594856394a5743264a89391832183)) = box251_gram21_run64 := by decide +kernel

private def box251_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram21_run64.bind (run (encodedSigns sides) 13 0xb451873176318431803197b0b890b5907590b250a1307310a6b8))).map Grid.toRows)
private def box251_gram21_run96 : Option (Grid 12) := box251_gram21_run96Rows.map Grid.ofRows
private theorem box251_gram21_run96_eq : (box251_gram21_run64.bind (run (encodedSigns sides) 13 0xb451873176318431803197b0b890b5907590b250a1307310a6b8)) = box251_gram21_run96 := by decide +kernel

private theorem box251_gram21_run : box251_gram19_right.bind (run (encodedSigns sides) 109 0xb451873176318431803197b0b890b5907590b250a1307310a6b892a852a84297b0a581959485a57492642154a893918384316431b031803197b0b590a930a730a23092a84297b186b0a5819594856394a5743264a89391832183908371437082867270629681b38173816381b8715041873176317531653184316431b0318031603197b0b890b5903250a930a730a230731060b992a84097b186b0a5819594856394a5743264a1539153a053714370828672706273816381b871b37143517631753184316431b031803160315031403197b0b890b590a2303210) = box251_gram21_run96 :=
  run_from_eq (encodedSigns sides) 32 77 0xb451873176318431803197b0b890b5907590b250a1307310a6b892a852a84297b0a581959485a57492642154a893918384316431b031803197b0b590a930a730a23092a84297b186b0a5819594856394a5743264a89391832183908371437082867270629681b38173816381b8715041873176317531653184316431b0318031603197b0b890b5903250a930a730a230731060b992a84097b186b0a5819594856394a5743264a1539153a053714370828672706273816381b871b37143517631753184316431b031803160315031403197b0b890b590a2303210 box251_gram21_run0_eq (run_from_eq (encodedSigns sides) 32 45 0xb451873176318431803197b0b890b5907590b250a1307310a6b892a852a84297b0a581959485a57492642154a893918384316431b031803197b0b590a930a730a23092a84297b186b0a5819594856394a5743264a89391832183908371437082867270629681b38173816381b8715041873176317531653184316431b0318031603197b0b890b5903250a930a730a230731060b992a84097b186 box251_gram21_run32_eq (run_from_eq (encodedSigns sides) 32 13 0xb451873176318431803197b0b890b5907590b250a1307310a6b892a852a84297b0a581959485a57492642154a893918384316431b031803197b0b590a930a730a23092a84297b186b0a5819594856394a5743264a89391832183 box251_gram21_run64_eq (box251_gram21_run96_eq)))

def box251_gram21 : Tree 12 := .close 109 0xb451873176318431803197b0b890b5907590b250a1307310a6b892a852a84297b0a581959485a57492642154a893918384316431b031803197b0b590a930a730a23092a84297b186b0a5819594856394a5743264a89391832183908371437082867270629681b38173816381b8715041873176317531653184316431b0318031603197b0b890b5903250a930a730a230731060b992a84097b186b0a5819594856394a5743264a1539153a053714370828672706273816381b871b37143517631753184316431b031803160315031403197b0b890b590a2303210
private theorem box251_gram21_checked : box251_gram21.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram19_right = true :=
  Tree.checkToFrom_close_eq box251_gram21_run (by decide +kernel)

def box251_gram19 : Tree 12 := .split 2 0xa9539853 1 3 (32923148754958) box251_gram20 box251_gram21
theorem box251_gram19_checked : box251_gram19.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram18_left = true :=
  Tree.checkToFrom_split_eq box251_gram19_run box251_gram19_left_eq box251_gram19_right_eq box251_gram20_checked box251_gram21_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
