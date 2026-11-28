module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box02.Bounds

/-! # Gram checks for row 22839 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram16_left.bind (run row22839Orientation.signs 1 0x4051))).map Grid.toRows)
private def box22839_2_gram17_run0 : Option (Grid 12) := box22839_2_gram17_run0Rows.map Grid.ofRows
private theorem box22839_2_gram17_run0_eq : (box22839_2_gram16_left.bind (run row22839Orientation.signs 1 0x4051)) = box22839_2_gram17_run0 := by decide +kernel

private theorem box22839_2_gram17_run : box22839_2_gram16_left.bind (run row22839Orientation.signs 1 0x4051) = box22839_2_gram17_run0 :=
  box22839_2_gram17_run0_eq

private def box22839_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram17_run0 0 0 0 5 (161737369898638) false).map Grid.toRows)
private def box22839_2_gram17_left : Option (Grid 12) := box22839_2_gram17_leftRows.map Grid.ofRows
private theorem box22839_2_gram17_left_eq : splitChild? row22839Orientation.signs box22839_2_gram17_run0 0 0 0 5 (161737369898638) false = box22839_2_gram17_left := by decide +kernel

private def box22839_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram17_run0 0 0 0 5 (161737369898638) true).map Grid.toRows)
private def box22839_2_gram17_right : Option (Grid 12) := box22839_2_gram17_rightRows.map Grid.ofRows
private theorem box22839_2_gram17_right_eq : splitChild? row22839Orientation.signs box22839_2_gram17_run0 0 0 0 5 (161737369898638) true = box22839_2_gram17_right := by decide +kernel

private def box22839_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram17_left.bind (run row22839Orientation.signs 32 0x8432428182714351425132518241532143214250215021305320321084ba54baa587b895a795847598539753853275328132827173518531823153215021b890b960b460215095402130532032107385b06598538053b062b052853281328271853182315021215095402130532053103210b26540515021649021506540213032106052405150216490956021502130321060528051502121506540))).map Grid.toRows)
private def box22839_2_gram18_run0 : Option (Grid 12) := box22839_2_gram18_run0Rows.map Grid.ofRows
private theorem box22839_2_gram18_run0_eq : (box22839_2_gram17_left.bind (run row22839Orientation.signs 32 0x8432428182714351425132518241532143214250215021305320321084ba54baa587b895a795847598539753853275328132827173518531823153215021b890b960b460215095402130532032107385b06598538053b062b052853281328271853182315021215095402130532053103210b26540515021649021506540213032106052405150216490956021502130321060528051502121506540)) = box22839_2_gram18_run0 := by decide +kernel

private def box22839_2_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram18_run0.bind (run row22839Orientation.signs 32 0x8432428182714351425132518241532143214250215021305320321084ba54baa587b895a795847598539753853275328132827173518531823153215021b890b960b460215095402130532032107385b06598538053b062b0528532))).map Grid.toRows)
private def box22839_2_gram18_run32 : Option (Grid 12) := box22839_2_gram18_run32Rows.map Grid.ofRows
private theorem box22839_2_gram18_run32_eq : (box22839_2_gram18_run0.bind (run row22839Orientation.signs 32 0x8432428182714351425132518241532143214250215021305320321084ba54baa587b895a795847598539753853275328132827173518531823153215021b890b960b460215095402130532032107385b06598538053b062b0528532)) = box22839_2_gram18_run32 := by decide +kernel

private def box22839_2_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram18_run32.bind (run row22839Orientation.signs 14 0x84324281827143514251325182415321432142502150213053203210))).map Grid.toRows)
private def box22839_2_gram18_run64 : Option (Grid 12) := box22839_2_gram18_run64Rows.map Grid.ofRows
private theorem box22839_2_gram18_run64_eq : (box22839_2_gram18_run32.bind (run row22839Orientation.signs 14 0x84324281827143514251325182415321432142502150213053203210)) = box22839_2_gram18_run64 := by decide +kernel

private theorem box22839_2_gram18_run : box22839_2_gram17_left.bind (run row22839Orientation.signs 78 0x8432428182714351425132518241532143214250215021305320321084ba54baa587b895a795847598539753853275328132827173518531823153215021b890b960b460215095402130532032107385b06598538053b062b052853281328271853182315021215095402130532053103210b26540515021649021506540213032106052405150216490956021502130321060528051502121506540) = box22839_2_gram18_run64 :=
  run_from_eq row22839Orientation.signs 32 46 0x8432428182714351425132518241532143214250215021305320321084ba54baa587b895a795847598539753853275328132827173518531823153215021b890b960b460215095402130532032107385b06598538053b062b052853281328271853182315021215095402130532053103210b26540515021649021506540213032106052405150216490956021502130321060528051502121506540 box22839_2_gram18_run0_eq (run_from_eq row22839Orientation.signs 32 14 0x8432428182714351425132518241532143214250215021305320321084ba54baa587b895a795847598539753853275328132827173518531823153215021b890b960b460215095402130532032107385b06598538053b062b0528532 box22839_2_gram18_run32_eq (box22839_2_gram18_run64_eq))

def box22839_2_gram18 : Tree 12 := .close 78 0x8432428182714351425132518241532143214250215021305320321084ba54baa587b895a795847598539753853275328132827173518531823153215021b890b960b460215095402130532032107385b06598538053b062b052853281328271853182315021215095402130532053103210b26540515021649021506540213032106052405150216490956021502130321060528051502121506540
private theorem box22839_2_gram18_checked : box22839_2_gram18.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box22839_2_gram18_run (by decide +kernel)

private def box22839_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram17_right.bind (run row22839Orientation.signs 1 0x6490))).map Grid.toRows)
private def box22839_2_gram19_run0 : Option (Grid 12) := box22839_2_gram19_run0Rows.map Grid.ofRows
private theorem box22839_2_gram19_run0_eq : (box22839_2_gram17_right.bind (run row22839Orientation.signs 1 0x6490)) = box22839_2_gram19_run0 := by decide +kernel

private theorem box22839_2_gram19_run : box22839_2_gram17_right.bind (run row22839Orientation.signs 1 0x6490) = box22839_2_gram19_run0 :=
  box22839_2_gram19_run0_eq

private def box22839_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram19_run0 0 0 4 5 (135742263295922) false).map Grid.toRows)
private def box22839_2_gram19_left : Option (Grid 12) := box22839_2_gram19_leftRows.map Grid.ofRows
private theorem box22839_2_gram19_left_eq : splitChild? row22839Orientation.signs box22839_2_gram19_run0 0 0 4 5 (135742263295922) false = box22839_2_gram19_left := by decide +kernel

private def box22839_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram19_run0 0 0 4 5 (135742263295922) true).map Grid.toRows)
private def box22839_2_gram19_right : Option (Grid 12) := box22839_2_gram19_rightRows.map Grid.ofRows
private theorem box22839_2_gram19_right_eq : splitChild? row22839Orientation.signs box22839_2_gram19_run0 0 0 4 5 (135742263295922) true = box22839_2_gram19_right := by decide +kernel

private def box22839_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram19_left.bind (run row22839Orientation.signs 5 0xb3966352405195416540))).map Grid.toRows)
private def box22839_2_gram20_run0 : Option (Grid 12) := box22839_2_gram20_run0Rows.map Grid.ofRows
private theorem box22839_2_gram20_run0_eq : (box22839_2_gram19_left.bind (run row22839Orientation.signs 5 0xb3966352405195416540)) = box22839_2_gram20_run0 := by decide +kernel

private theorem box22839_2_gram20_run : box22839_2_gram19_left.bind (run row22839Orientation.signs 5 0xb3966352405195416540) = box22839_2_gram20_run0 :=
  box22839_2_gram20_run0_eq

private def box22839_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram20_run0 0 0 0 5 (183316780378975) false).map Grid.toRows)
private def box22839_2_gram20_left : Option (Grid 12) := box22839_2_gram20_leftRows.map Grid.ofRows
private theorem box22839_2_gram20_left_eq : splitChild? row22839Orientation.signs box22839_2_gram20_run0 0 0 0 5 (183316780378975) false = box22839_2_gram20_left := by decide +kernel

private def box22839_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram20_run0 0 0 0 5 (183316780378975) true).map Grid.toRows)
private def box22839_2_gram20_right : Option (Grid 12) := box22839_2_gram20_rightRows.map Grid.ofRows
private theorem box22839_2_gram20_right_eq : splitChild? row22839Orientation.signs box22839_2_gram20_run0 0 0 0 5 (183316780378975) true = box22839_2_gram20_right := by decide +kernel

private def box22839_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram20_left.bind (run row22839Orientation.signs 31 0xb4858475b8a48574b8548541b46084bab8958475b054b890b960b460b054b062b460b2659853b062b052649095406540b265605280514051853165405310))).map Grid.toRows)
private def box22839_2_gram21_run0 : Option (Grid 12) := box22839_2_gram21_run0Rows.map Grid.ofRows
private theorem box22839_2_gram21_run0_eq : (box22839_2_gram20_left.bind (run row22839Orientation.signs 31 0xb4858475b8a48574b8548541b46084bab8958475b054b890b960b460b054b062b460b2659853b062b052649095406540b265605280514051853165405310)) = box22839_2_gram21_run0 := by decide +kernel

private theorem box22839_2_gram21_run : box22839_2_gram20_left.bind (run row22839Orientation.signs 31 0xb4858475b8a48574b8548541b46084bab8958475b054b890b960b460b054b062b460b2659853b062b052649095406540b265605280514051853165405310) = box22839_2_gram21_run0 :=
  box22839_2_gram21_run0_eq

def box22839_2_gram21 : Tree 12 := .close 31 0xb4858475b8a48574b8548541b46084bab8958475b054b890b960b460b054b062b460b2659853b062b052649095406540b265605280514051853165405310
private theorem box22839_2_gram21_checked : box22839_2_gram21.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box22839_2_gram21_run (by decide +kernel)

private def box22839_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram20_right.bind (run row22839Orientation.signs 1 0x5310))).map Grid.toRows)
private def box22839_2_gram22_run0 : Option (Grid 12) := box22839_2_gram22_run0Rows.map Grid.ofRows
private theorem box22839_2_gram22_run0_eq : (box22839_2_gram20_right.bind (run row22839Orientation.signs 1 0x5310)) = box22839_2_gram22_run0 := by decide +kernel

private theorem box22839_2_gram22_run : box22839_2_gram20_right.bind (run row22839Orientation.signs 1 0x5310) = box22839_2_gram22_run0 :=
  box22839_2_gram22_run0_eq

private def box22839_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram22_run0 0 0 4 5 (124216608702024) false).map Grid.toRows)
private def box22839_2_gram22_left : Option (Grid 12) := box22839_2_gram22_leftRows.map Grid.ofRows
private theorem box22839_2_gram22_left_eq : splitChild? row22839Orientation.signs box22839_2_gram22_run0 0 0 4 5 (124216608702024) false = box22839_2_gram22_left := by decide +kernel

private def box22839_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram22_run0 0 0 4 5 (124216608702024) true).map Grid.toRows)
private def box22839_2_gram22_right : Option (Grid 12) := box22839_2_gram22_rightRows.map Grid.ofRows
private theorem box22839_2_gram22_right_eq : splitChild? row22839Orientation.signs box22839_2_gram22_run0 0 0 4 5 (124216608702024) true = box22839_2_gram22_right := by decide +kernel

private def box22839_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram22_left.bind (run row22839Orientation.signs 1 0x4051))).map Grid.toRows)
private def box22839_2_gram23_run0 : Option (Grid 12) := box22839_2_gram23_run0Rows.map Grid.ofRows
private theorem box22839_2_gram23_run0_eq : (box22839_2_gram22_left.bind (run row22839Orientation.signs 1 0x4051)) = box22839_2_gram23_run0 := by decide +kernel

private theorem box22839_2_gram23_run : box22839_2_gram22_left.bind (run row22839Orientation.signs 1 0x4051) = box22839_2_gram23_run0 :=
  box22839_2_gram23_run0_eq

private def box22839_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram23_run0 0 0 0 5 (194106485619143) false).map Grid.toRows)
private def box22839_2_gram23_left : Option (Grid 12) := box22839_2_gram23_leftRows.map Grid.ofRows
private theorem box22839_2_gram23_left_eq : splitChild? row22839Orientation.signs box22839_2_gram23_run0 0 0 0 5 (194106485619143) false = box22839_2_gram23_left := by decide +kernel

private def box22839_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram23_run0 0 0 0 5 (194106485619143) true).map Grid.toRows)
private def box22839_2_gram23_right : Option (Grid 12) := box22839_2_gram23_rightRows.map Grid.ofRows
private theorem box22839_2_gram23_right_eq : splitChild? row22839Orientation.signs box22839_2_gram23_run0 0 0 0 5 (194106485619143) true = box22839_2_gram23_right := by decide +kernel

private def box22839_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram23_left.bind (run row22839Orientation.signs 25 0x843242818251854184bab8959853853284328271b960b460b0544253b06260523210b2654351405185312150954065405310))).map Grid.toRows)
private def box22839_2_gram24_run0 : Option (Grid 12) := box22839_2_gram24_run0Rows.map Grid.ofRows
private theorem box22839_2_gram24_run0_eq : (box22839_2_gram23_left.bind (run row22839Orientation.signs 25 0x843242818251854184bab8959853853284328271b960b460b0544253b06260523210b2654351405185312150954065405310)) = box22839_2_gram24_run0 := by decide +kernel

private theorem box22839_2_gram24_run : box22839_2_gram23_left.bind (run row22839Orientation.signs 25 0x843242818251854184bab8959853853284328271b960b460b0544253b06260523210b2654351405185312150954065405310) = box22839_2_gram24_run0 :=
  box22839_2_gram24_run0_eq

def box22839_2_gram24 : Tree 12 := .close 25 0x843242818251854184bab8959853853284328271b960b460b0544253b06260523210b2654351405185312150954065405310
private theorem box22839_2_gram24_checked : box22839_2_gram24.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box22839_2_gram24_run (by decide +kernel)

private def box22839_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram23_right.bind (run row22839Orientation.signs 5 0xb3544351325021505310))).map Grid.toRows)
private def box22839_2_gram25_run0 : Option (Grid 12) := box22839_2_gram25_run0Rows.map Grid.ofRows
private theorem box22839_2_gram25_run0_eq : (box22839_2_gram23_right.bind (run row22839Orientation.signs 5 0xb3544351325021505310)) = box22839_2_gram25_run0 := by decide +kernel

private theorem box22839_2_gram25_run : box22839_2_gram23_right.bind (run row22839Orientation.signs 5 0xb3544351325021505310) = box22839_2_gram25_run0 :=
  box22839_2_gram25_run0_eq

private def box22839_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram25_run0 0 0 4 5 (118453781405075) false).map Grid.toRows)
private def box22839_2_gram25_left : Option (Grid 12) := box22839_2_gram25_leftRows.map Grid.ofRows
private theorem box22839_2_gram25_left_eq : splitChild? row22839Orientation.signs box22839_2_gram25_run0 0 0 4 5 (118453781405075) false = box22839_2_gram25_left := by decide +kernel

private def box22839_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram25_run0 0 0 4 5 (118453781405075) true).map Grid.toRows)
private def box22839_2_gram25_right : Option (Grid 12) := box22839_2_gram25_rightRows.map Grid.ofRows
private theorem box22839_2_gram25_right_eq : splitChild? row22839Orientation.signs box22839_2_gram25_run0 0 0 4 5 (118453781405075) true = box22839_2_gram25_right := by decide +kernel

private def box22839_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram25_left.bind (run row22839Orientation.signs 23 0x84bab895b8a4b960b460b095b054b043843282719541b460b3547154b05442539143b04360524351405195406540))).map Grid.toRows)
private def box22839_2_gram26_run0 : Option (Grid 12) := box22839_2_gram26_run0Rows.map Grid.ofRows
private theorem box22839_2_gram26_run0_eq : (box22839_2_gram25_left.bind (run row22839Orientation.signs 23 0x84bab895b8a4b960b460b095b054b043843282719541b460b3547154b05442539143b04360524351405195406540)) = box22839_2_gram26_run0 := by decide +kernel

private theorem box22839_2_gram26_run : box22839_2_gram25_left.bind (run row22839Orientation.signs 23 0x84bab895b8a4b960b460b095b054b043843282719541b460b3547154b05442539143b04360524351405195406540) = box22839_2_gram26_run0 :=
  box22839_2_gram26_run0_eq

def box22839_2_gram26 : Tree 12 := .close 23 0x84bab895b8a4b960b460b095b054b043843282719541b460b3547154b05442539143b04360524351405195406540
private theorem box22839_2_gram26_checked : box22839_2_gram26.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram25_left = true :=
  Tree.checkToFrom_close_eq box22839_2_gram26_run (by decide +kernel)

private def box22839_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram25_right.bind (run row22839Orientation.signs 15 0x84bab895853284328271b960b460b0544253b043b3547154435140519540))).map Grid.toRows)
private def box22839_2_gram27_run0 : Option (Grid 12) := box22839_2_gram27_run0Rows.map Grid.ofRows
private theorem box22839_2_gram27_run0_eq : (box22839_2_gram25_right.bind (run row22839Orientation.signs 15 0x84bab895853284328271b960b460b0544253b043b3547154435140519540)) = box22839_2_gram27_run0 := by decide +kernel

private theorem box22839_2_gram27_run : box22839_2_gram25_right.bind (run row22839Orientation.signs 15 0x84bab895853284328271b960b460b0544253b043b3547154435140519540) = box22839_2_gram27_run0 :=
  box22839_2_gram27_run0_eq

def box22839_2_gram27 : Tree 12 := .close 15 0x84bab895853284328271b960b460b0544253b043b3547154435140519540
private theorem box22839_2_gram27_checked : box22839_2_gram27.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box22839_2_gram27_run (by decide +kernel)

def box22839_2_gram25 : Tree 12 := .split 5 0xb3544351325021505310 4 5 (118453781405075) box22839_2_gram26 box22839_2_gram27
private theorem box22839_2_gram25_checked : box22839_2_gram25.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram23_right = true :=
  Tree.checkToFrom_split_eq box22839_2_gram25_run box22839_2_gram25_left_eq box22839_2_gram25_right_eq box22839_2_gram26_checked box22839_2_gram27_checked

def box22839_2_gram23 : Tree 12 := .split 1 0x4051 0 5 (194106485619143) box22839_2_gram24 box22839_2_gram25
private theorem box22839_2_gram23_checked : box22839_2_gram23.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram22_left = true :=
  Tree.checkToFrom_split_eq box22839_2_gram23_run box22839_2_gram23_left_eq box22839_2_gram23_right_eq box22839_2_gram24_checked box22839_2_gram25_checked

private def box22839_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram22_right.bind (run row22839Orientation.signs 4 0x9541a15491434351))).map Grid.toRows)
private def box22839_2_gram28_run0 : Option (Grid 12) := box22839_2_gram28_run0Rows.map Grid.ofRows
private theorem box22839_2_gram28_run0_eq : (box22839_2_gram22_right.bind (run row22839Orientation.signs 4 0x9541a15491434351)) = box22839_2_gram28_run0 := by decide +kernel

private theorem box22839_2_gram28_run : box22839_2_gram22_right.bind (run row22839Orientation.signs 4 0x9541a15491434351) = box22839_2_gram28_run0 :=
  box22839_2_gram28_run0_eq

private def box22839_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram28_run0 0 0 0 5 (194106485619143) false).map Grid.toRows)
private def box22839_2_gram28_left : Option (Grid 12) := box22839_2_gram28_leftRows.map Grid.ofRows
private theorem box22839_2_gram28_left_eq : splitChild? row22839Orientation.signs box22839_2_gram28_run0 0 0 0 5 (194106485619143) false = box22839_2_gram28_left := by decide +kernel

private def box22839_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram28_run0 0 0 0 5 (194106485619143) true).map Grid.toRows)
private def box22839_2_gram28_right : Option (Grid 12) := box22839_2_gram28_rightRows.map Grid.ofRows
private theorem box22839_2_gram28_right_eq : splitChild? row22839Orientation.signs box22839_2_gram28_run0 0 0 0 5 (194106485619143) true = box22839_2_gram28_right := by decide +kernel

private def box22839_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram28_left.bind (run row22839Orientation.signs 27 0x53a8a5b6a6b585a4a354a540a5b68432a590a64065408430a0834253a041802164903210a398a3546052827143518051405121505310))).map Grid.toRows)
private def box22839_2_gram29_run0 : Option (Grid 12) := box22839_2_gram29_run0Rows.map Grid.ofRows
private theorem box22839_2_gram29_run0_eq : (box22839_2_gram28_left.bind (run row22839Orientation.signs 27 0x53a8a5b6a6b585a4a354a540a5b68432a590a64065408430a0834253a041802164903210a398a3546052827143518051405121505310)) = box22839_2_gram29_run0 := by decide +kernel

private theorem box22839_2_gram29_run : box22839_2_gram28_left.bind (run row22839Orientation.signs 27 0x53a8a5b6a6b585a4a354a540a5b68432a590a64065408430a0834253a041802164903210a398a3546052827143518051405121505310) = box22839_2_gram29_run0 :=
  box22839_2_gram29_run0_eq

def box22839_2_gram29 : Tree 12 := .close 27 0x53a8a5b6a6b585a4a354a540a5b68432a590a64065408430a0834253a041802164903210a398a3546052827143518051405121505310
private theorem box22839_2_gram29_checked : box22839_2_gram29.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram28_left = true :=
  Tree.checkToFrom_close_eq box22839_2_gram29_run (by decide +kernel)

private def box22839_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram28_right.bind (run row22839Orientation.signs 32 0x32a5a385a27585a475a4a574a274a754a583a7537532a7818451321084ba85a973a8a198a5b6a6b5b895a79585a4a354a1546593985321536352a590b460a64085a9a398a5b6b9a66593a0839853b04363528532843282718021a590b460a640843032106593a0832153b0438271a041802164903210a398b095b354a35480939853425321539543904363528271435140513250215065405310))).map Grid.toRows)
private def box22839_2_gram30_run0 : Option (Grid 12) := box22839_2_gram30_run0Rows.map Grid.ofRows
private theorem box22839_2_gram30_run0_eq : (box22839_2_gram28_right.bind (run row22839Orientation.signs 32 0x32a5a385a27585a475a4a574a274a754a583a7537532a7818451321084ba85a973a8a198a5b6a6b5b895a79585a4a354a1546593985321536352a590b460a64085a9a398a5b6b9a66593a0839853b04363528532843282718021a590b460a640843032106593a0832153b0438271a041802164903210a398b095b354a35480939853425321539543904363528271435140513250215065405310)) = box22839_2_gram30_run0 := by decide +kernel

private def box22839_2_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram30_run0.bind (run row22839Orientation.signs 32 0x32a5a385a27585a475a4a574a274a754a583a7537532a7818451321084ba85a973a8a198a5b6a6b5b895a79585a4a354a1546593985321536352a590b460a64085a9a398a5b6b9a66593a0839853b04363528532843282718021))).map Grid.toRows)
private def box22839_2_gram30_run32 : Option (Grid 12) := box22839_2_gram30_run32Rows.map Grid.ofRows
private theorem box22839_2_gram30_run32_eq : (box22839_2_gram30_run0.bind (run row22839Orientation.signs 32 0x32a5a385a27585a475a4a574a274a754a583a7537532a7818451321084ba85a973a8a198a5b6a6b5b895a79585a4a354a1546593985321536352a590b460a64085a9a398a5b6b9a66593a0839853b04363528532843282718021)) = box22839_2_gram30_run32 := by decide +kernel

private def box22839_2_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram30_run32.bind (run row22839Orientation.signs 13 0x32a5a385a27585a475a4a574a274a754a583a7537532a7818451))).map Grid.toRows)
private def box22839_2_gram30_run64 : Option (Grid 12) := box22839_2_gram30_run64Rows.map Grid.ofRows
private theorem box22839_2_gram30_run64_eq : (box22839_2_gram30_run32.bind (run row22839Orientation.signs 13 0x32a5a385a27585a475a4a574a274a754a583a7537532a7818451)) = box22839_2_gram30_run64 := by decide +kernel

private theorem box22839_2_gram30_run : box22839_2_gram28_right.bind (run row22839Orientation.signs 77 0x32a5a385a27585a475a4a574a274a754a583a7537532a7818451321084ba85a973a8a198a5b6a6b5b895a79585a4a354a1546593985321536352a590b460a64085a9a398a5b6b9a66593a0839853b04363528532843282718021a590b460a640843032106593a0832153b0438271a041802164903210a398b095b354a35480939853425321539543904363528271435140513250215065405310) = box22839_2_gram30_run64 :=
  run_from_eq row22839Orientation.signs 32 45 0x32a5a385a27585a475a4a574a274a754a583a7537532a7818451321084ba85a973a8a198a5b6a6b5b895a79585a4a354a1546593985321536352a590b460a64085a9a398a5b6b9a66593a0839853b04363528532843282718021a590b460a640843032106593a0832153b0438271a041802164903210a398b095b354a35480939853425321539543904363528271435140513250215065405310 box22839_2_gram30_run0_eq (run_from_eq row22839Orientation.signs 32 13 0x32a5a385a27585a475a4a574a274a754a583a7537532a7818451321084ba85a973a8a198a5b6a6b5b895a79585a4a354a1546593985321536352a590b460a64085a9a398a5b6b9a66593a0839853b04363528532843282718021 box22839_2_gram30_run32_eq (box22839_2_gram30_run64_eq))

def box22839_2_gram30 : Tree 12 := .close 77 0x32a5a385a27585a475a4a574a274a754a583a7537532a7818451321084ba85a973a8a198a5b6a6b5b895a79585a4a354a1546593985321536352a590b460a64085a9a398a5b6b9a66593a0839853b04363528532843282718021a590b460a640843032106593a0832153b0438271a041802164903210a398b095b354a35480939853425321539543904363528271435140513250215065405310
private theorem box22839_2_gram30_checked : box22839_2_gram30.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram28_right = true :=
  Tree.checkToFrom_close_eq box22839_2_gram30_run (by decide +kernel)

def box22839_2_gram28 : Tree 12 := .split 4 0x9541a15491434351 0 5 (194106485619143) box22839_2_gram29 box22839_2_gram30
private theorem box22839_2_gram28_checked : box22839_2_gram28.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram22_right = true :=
  Tree.checkToFrom_split_eq box22839_2_gram28_run box22839_2_gram28_left_eq box22839_2_gram28_right_eq box22839_2_gram29_checked box22839_2_gram30_checked

def box22839_2_gram22 : Tree 12 := .split 1 0x5310 4 5 (124216608702024) box22839_2_gram23 box22839_2_gram28
private theorem box22839_2_gram22_checked : box22839_2_gram22.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram20_right = true :=
  Tree.checkToFrom_split_eq box22839_2_gram22_run box22839_2_gram22_left_eq box22839_2_gram22_right_eq box22839_2_gram23_checked box22839_2_gram28_checked

def box22839_2_gram20 : Tree 12 := .split 5 0xb3966352405195416540 0 5 (183316780378975) box22839_2_gram21 box22839_2_gram22
private theorem box22839_2_gram20_checked : box22839_2_gram20.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram19_left = true :=
  Tree.checkToFrom_split_eq box22839_2_gram20_run box22839_2_gram20_left_eq box22839_2_gram20_right_eq box22839_2_gram21_checked box22839_2_gram22_checked

private def box22839_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram19_right.bind (run row22839Orientation.signs 5 0xb39663404375a1544051))).map Grid.toRows)
private def box22839_2_gram31_run0 : Option (Grid 12) := box22839_2_gram31_run0Rows.map Grid.ofRows
private theorem box22839_2_gram31_run0_eq : (box22839_2_gram19_right.bind (run row22839Orientation.signs 5 0xb39663404375a1544051)) = box22839_2_gram31_run0 := by decide +kernel

private theorem box22839_2_gram31_run : box22839_2_gram19_right.bind (run row22839Orientation.signs 5 0xb39663404375a1544051) = box22839_2_gram31_run0 :=
  box22839_2_gram31_run0_eq

private def box22839_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram31_run0 0 0 0 5 (183316780378975) false).map Grid.toRows)
private def box22839_2_gram31_left : Option (Grid 12) := box22839_2_gram31_leftRows.map Grid.ofRows
private theorem box22839_2_gram31_left_eq : splitChild? row22839Orientation.signs box22839_2_gram31_run0 0 0 0 5 (183316780378975) false = box22839_2_gram31_left := by decide +kernel

private def box22839_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram31_run0 0 0 0 5 (183316780378975) true).map Grid.toRows)
private def box22839_2_gram31_right : Option (Grid 12) := box22839_2_gram31_rightRows.map Grid.ofRows
private theorem box22839_2_gram31_right_eq : splitChild? row22839Orientation.signs box22839_2_gram31_run0 0 0 0 5 (183316780378975) true = box22839_2_gram31_right := by decide +kernel

private def box22839_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram31_left.bind (run row22839Orientation.signs 18 0xa57375323210a398a795985321539541a041649095409143605273514351405165405310))).map Grid.toRows)
private def box22839_2_gram32_run0 : Option (Grid 12) := box22839_2_gram32_run0Rows.map Grid.ofRows
private theorem box22839_2_gram32_run0_eq : (box22839_2_gram31_left.bind (run row22839Orientation.signs 18 0xa57375323210a398a795985321539541a041649095409143605273514351405165405310)) = box22839_2_gram32_run0 := by decide +kernel

private theorem box22839_2_gram32_run : box22839_2_gram31_left.bind (run row22839Orientation.signs 18 0xa57375323210a398a795985321539541a041649095409143605273514351405165405310) = box22839_2_gram32_run0 :=
  box22839_2_gram32_run0_eq

private def box22839_2_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram32_run0 0 0 4 5 (147267917889820) false).map Grid.toRows)
private def box22839_2_gram32_left : Option (Grid 12) := box22839_2_gram32_leftRows.map Grid.ofRows
private theorem box22839_2_gram32_left_eq : splitChild? row22839Orientation.signs box22839_2_gram32_run0 0 0 4 5 (147267917889820) false = box22839_2_gram32_left := by decide +kernel

private def box22839_2_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram32_run0 0 0 4 5 (147267917889820) true).map Grid.toRows)
private def box22839_2_gram32_right : Option (Grid 12) := box22839_2_gram32_rightRows.map Grid.ofRows
private theorem box22839_2_gram32_right_eq : splitChild? row22839Orientation.signs box22839_2_gram32_run0 0 0 4 5 (147267917889820) true = box22839_2_gram32_right := by decide +kernel

private def box22839_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram32_left.bind (run row22839Orientation.signs 23 0xa587a5b6a6b585a4a7538451843065ba85a9a5b6a6b5a640a540a0839853954065408095a354a054435140519541))).map Grid.toRows)
private def box22839_2_gram33_run0 : Option (Grid 12) := box22839_2_gram33_run0Rows.map Grid.ofRows
private theorem box22839_2_gram33_run0_eq : (box22839_2_gram32_left.bind (run row22839Orientation.signs 23 0xa587a5b6a6b585a4a7538451843065ba85a9a5b6a6b5a640a540a0839853954065408095a354a054435140519541)) = box22839_2_gram33_run0 := by decide +kernel

private theorem box22839_2_gram33_run : box22839_2_gram32_left.bind (run row22839Orientation.signs 23 0xa587a5b6a6b585a4a7538451843065ba85a9a5b6a6b5a640a540a0839853954065408095a354a054435140519541) = box22839_2_gram33_run0 :=
  box22839_2_gram33_run0_eq

def box22839_2_gram33 : Tree 12 := .close 23 0xa587a5b6a6b585a4a7538451843065ba85a9a5b6a6b5a640a540a0839853954065408095a354a054435140519541
private theorem box22839_2_gram33_checked : box22839_2_gram33.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram32_left = true :=
  Tree.checkToFrom_close_eq box22839_2_gram33_run (by decide +kernel)

private def box22839_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram32_right.bind (run row22839Orientation.signs 16 0x65baa5b6a6b5a640a540a598a054a083a398a0958095a3549853435140519540))).map Grid.toRows)
private def box22839_2_gram34_run0 : Option (Grid 12) := box22839_2_gram34_run0Rows.map Grid.ofRows
private theorem box22839_2_gram34_run0_eq : (box22839_2_gram32_right.bind (run row22839Orientation.signs 16 0x65baa5b6a6b5a640a540a598a054a083a398a0958095a3549853435140519540)) = box22839_2_gram34_run0 := by decide +kernel

private theorem box22839_2_gram34_run : box22839_2_gram32_right.bind (run row22839Orientation.signs 16 0x65baa5b6a6b5a640a540a598a054a083a398a0958095a3549853435140519540) = box22839_2_gram34_run0 :=
  box22839_2_gram34_run0_eq

def box22839_2_gram34 : Tree 12 := .close 16 0x65baa5b6a6b5a640a540a598a054a083a398a0958095a3549853435140519540
private theorem box22839_2_gram34_checked : box22839_2_gram34.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram32_right = true :=
  Tree.checkToFrom_close_eq box22839_2_gram34_run (by decide +kernel)

def box22839_2_gram32 : Tree 12 := .split 18 0xa57375323210a398a795985321539541a041649095409143605273514351405165405310 4 5 (147267917889820) box22839_2_gram33 box22839_2_gram34
private theorem box22839_2_gram32_checked : box22839_2_gram32.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram31_left = true :=
  Tree.checkToFrom_split_eq box22839_2_gram32_run box22839_2_gram32_left_eq box22839_2_gram32_right_eq box22839_2_gram33_checked box22839_2_gram34_checked

private def box22839_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram31_right.bind (run row22839Orientation.signs 16 0x6593635265936352659391439541439063403240425391439043439043515310))).map Grid.toRows)
private def box22839_2_gram35_run0 : Option (Grid 12) := box22839_2_gram35_run0Rows.map Grid.ofRows
private theorem box22839_2_gram35_run0_eq : (box22839_2_gram31_right.bind (run row22839Orientation.signs 16 0x6593635265936352659391439541439063403240425391439043439043515310)) = box22839_2_gram35_run0 := by decide +kernel

private theorem box22839_2_gram35_run : box22839_2_gram31_right.bind (run row22839Orientation.signs 16 0x6593635265936352659391439541439063403240425391439043439043515310) = box22839_2_gram35_run0 :=
  box22839_2_gram35_run0_eq

private def box22839_2_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram35_run0 0 0 4 5 (147267917889820) false).map Grid.toRows)
private def box22839_2_gram35_left : Option (Grid 12) := box22839_2_gram35_leftRows.map Grid.ofRows
private theorem box22839_2_gram35_left_eq : splitChild? row22839Orientation.signs box22839_2_gram35_run0 0 0 4 5 (147267917889820) false = box22839_2_gram35_left := by decide +kernel

private def box22839_2_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram35_run0 0 0 4 5 (147267917889820) true).map Grid.toRows)
private def box22839_2_gram35_right : Option (Grid 12) := box22839_2_gram35_rightRows.map Grid.ofRows
private theorem box22839_2_gram35_right_eq : splitChild? row22839Orientation.signs box22839_2_gram35_run0 0 0 4 5 (147267917889820) true = box22839_2_gram35_right := by decide +kernel

private def box22839_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram35_left.bind (run row22839Orientation.signs 32 0x53a7a5b6a6b5a7959785738585a4a35465936352a7818451a940a640a540843065ba85a9a398a5b6a6b580a4a154a05498a36593a0836352a940a640a540a5b680a4a354a0546593a0836352a590a6403240a5b6a3546593a08342536352a041a6408430a5b6a354a15465938093a083985363529541a041a640a5b6a354a1546593a08391436352a640a398a5b6a35465938093a08398536352954164904390a6406340a35465938093a08398539143904363529541a04164904390a3988475a354a154659380939853914390436352435140519541))).map Grid.toRows)
private def box22839_2_gram36_run0 : Option (Grid 12) := box22839_2_gram36_run0Rows.map Grid.ofRows
private theorem box22839_2_gram36_run0_eq : (box22839_2_gram35_left.bind (run row22839Orientation.signs 32 0x53a7a5b6a6b5a7959785738585a4a35465936352a7818451a940a640a540843065ba85a9a398a5b6a6b580a4a154a05498a36593a0836352a940a640a540a5b680a4a354a0546593a0836352a590a6403240a5b6a3546593a08342536352a041a6408430a5b6a354a15465938093a083985363529541a041a640a5b6a354a1546593a08391436352a640a398a5b6a35465938093a08398536352954164904390a6406340a35465938093a08398539143904363529541a04164904390a3988475a354a154659380939853914390436352435140519541)) = box22839_2_gram36_run0 := by decide +kernel

private def box22839_2_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram36_run0.bind (run row22839Orientation.signs 32 0x53a7a5b6a6b5a7959785738585a4a35465936352a7818451a940a640a540843065ba85a9a398a5b6a6b580a4a154a05498a36593a0836352a940a640a540a5b680a4a354a0546593a0836352a590a6403240a5b6a3546593a08342536352a041a6408430a5b6a354a15465938093a083985363529541a041a640a5b6a354a1546593a08391436352a640a398a5b6a35465938093a083))).map Grid.toRows)
private def box22839_2_gram36_run32 : Option (Grid 12) := box22839_2_gram36_run32Rows.map Grid.ofRows
private theorem box22839_2_gram36_run32_eq : (box22839_2_gram36_run0.bind (run row22839Orientation.signs 32 0x53a7a5b6a6b5a7959785738585a4a35465936352a7818451a940a640a540843065ba85a9a398a5b6a6b580a4a154a05498a36593a0836352a940a640a540a5b680a4a354a0546593a0836352a590a6403240a5b6a3546593a08342536352a041a6408430a5b6a354a15465938093a083985363529541a041a640a5b6a354a1546593a08391436352a640a398a5b6a35465938093a083)) = box22839_2_gram36_run32 := by decide +kernel

private def box22839_2_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram36_run32.bind (run row22839Orientation.signs 32 0x53a7a5b6a6b5a7959785738585a4a35465936352a7818451a940a640a540843065ba85a9a398a5b6a6b580a4a154a05498a36593a0836352a940a640a540a5b680a4a354a0546593a0836352a590a6403240a5b6a354))).map Grid.toRows)
private def box22839_2_gram36_run64 : Option (Grid 12) := box22839_2_gram36_run64Rows.map Grid.ofRows
private theorem box22839_2_gram36_run64_eq : (box22839_2_gram36_run32.bind (run row22839Orientation.signs 32 0x53a7a5b6a6b5a7959785738585a4a35465936352a7818451a940a640a540843065ba85a9a398a5b6a6b580a4a154a05498a36593a0836352a940a640a540a5b680a4a354a0546593a0836352a590a6403240a5b6a354)) = box22839_2_gram36_run64 := by decide +kernel

private def box22839_2_gram36_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram36_run64.bind (run row22839Orientation.signs 11 0x53a7a5b6a6b5a7959785738585a4a35465936352a781))).map Grid.toRows)
private def box22839_2_gram36_run96 : Option (Grid 12) := box22839_2_gram36_run96Rows.map Grid.ofRows
private theorem box22839_2_gram36_run96_eq : (box22839_2_gram36_run64.bind (run row22839Orientation.signs 11 0x53a7a5b6a6b5a7959785738585a4a35465936352a781)) = box22839_2_gram36_run96 := by decide +kernel

private theorem box22839_2_gram36_run : box22839_2_gram35_left.bind (run row22839Orientation.signs 107 0x53a7a5b6a6b5a7959785738585a4a35465936352a7818451a940a640a540843065ba85a9a398a5b6a6b580a4a154a05498a36593a0836352a940a640a540a5b680a4a354a0546593a0836352a590a6403240a5b6a3546593a08342536352a041a6408430a5b6a354a15465938093a083985363529541a041a640a5b6a354a1546593a08391436352a640a398a5b6a35465938093a08398536352954164904390a6406340a35465938093a08398539143904363529541a04164904390a3988475a354a154659380939853914390436352435140519541) = box22839_2_gram36_run96 :=
  run_from_eq row22839Orientation.signs 32 75 0x53a7a5b6a6b5a7959785738585a4a35465936352a7818451a940a640a540843065ba85a9a398a5b6a6b580a4a154a05498a36593a0836352a940a640a540a5b680a4a354a0546593a0836352a590a6403240a5b6a3546593a08342536352a041a6408430a5b6a354a15465938093a083985363529541a041a640a5b6a354a1546593a08391436352a640a398a5b6a35465938093a08398536352954164904390a6406340a35465938093a08398539143904363529541a04164904390a3988475a354a154659380939853914390436352435140519541 box22839_2_gram36_run0_eq (run_from_eq row22839Orientation.signs 32 43 0x53a7a5b6a6b5a7959785738585a4a35465936352a7818451a940a640a540843065ba85a9a398a5b6a6b580a4a154a05498a36593a0836352a940a640a540a5b680a4a354a0546593a0836352a590a6403240a5b6a3546593a08342536352a041a6408430a5b6a354a15465938093a083985363529541a041a640a5b6a354a1546593a08391436352a640a398a5b6a35465938093a083 box22839_2_gram36_run32_eq (run_from_eq row22839Orientation.signs 32 11 0x53a7a5b6a6b5a7959785738585a4a35465936352a7818451a940a640a540843065ba85a9a398a5b6a6b580a4a154a05498a36593a0836352a940a640a540a5b680a4a354a0546593a0836352a590a6403240a5b6a354 box22839_2_gram36_run64_eq (box22839_2_gram36_run96_eq)))

def box22839_2_gram36 : Tree 12 := .close 107 0x53a7a5b6a6b5a7959785738585a4a35465936352a7818451a940a640a540843065ba85a9a398a5b6a6b580a4a154a05498a36593a0836352a940a640a540a5b680a4a354a0546593a0836352a590a6403240a5b6a3546593a08342536352a041a6408430a5b6a354a15465938093a083985363529541a041a640a5b6a354a1546593a08391436352a640a398a5b6a35465938093a08398536352954164904390a6406340a35465938093a08398539143904363529541a04164904390a3988475a354a154659380939853914390436352435140519541
private theorem box22839_2_gram36_checked : box22839_2_gram36.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram35_left = true :=
  Tree.checkToFrom_close_eq box22839_2_gram36_run (by decide +kernel)

private def box22839_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram35_right.bind (run row22839Orientation.signs 32 0xa98398a0a940a34080a9a0b6a6b5b095a0546593a083b0439043635260429541a5906490b960b460a640b095a095a35465938093a083985342539143b043604295415341649043903240a398b354a35480939853425395439143904343514051a541))).map Grid.toRows)
private def box22839_2_gram37_run0 : Option (Grid 12) := box22839_2_gram37_run0Rows.map Grid.ofRows
private theorem box22839_2_gram37_run0_eq : (box22839_2_gram35_right.bind (run row22839Orientation.signs 32 0xa98398a0a940a34080a9a0b6a6b5b095a0546593a083b0439043635260429541a5906490b960b460a640b095a095a35465938093a083985342539143b043604295415341649043903240a398b354a35480939853425395439143904343514051a541)) = box22839_2_gram37_run0 := by decide +kernel

private def box22839_2_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram37_run0.bind (run row22839Orientation.signs 17 0xa98398a0a940a34080a9a0b6a6b5b095a0546593a083b0439043635260429541a590))).map Grid.toRows)
private def box22839_2_gram37_run32 : Option (Grid 12) := box22839_2_gram37_run32Rows.map Grid.ofRows
private theorem box22839_2_gram37_run32_eq : (box22839_2_gram37_run0.bind (run row22839Orientation.signs 17 0xa98398a0a940a34080a9a0b6a6b5b095a0546593a083b0439043635260429541a590)) = box22839_2_gram37_run32 := by decide +kernel

private theorem box22839_2_gram37_run : box22839_2_gram35_right.bind (run row22839Orientation.signs 49 0xa98398a0a940a34080a9a0b6a6b5b095a0546593a083b0439043635260429541a5906490b960b460a640b095a095a35465938093a083985342539143b043604295415341649043903240a398b354a35480939853425395439143904343514051a541) = box22839_2_gram37_run32 :=
  run_from_eq row22839Orientation.signs 32 17 0xa98398a0a940a34080a9a0b6a6b5b095a0546593a083b0439043635260429541a5906490b960b460a640b095a095a35465938093a083985342539143b043604295415341649043903240a398b354a35480939853425395439143904343514051a541 box22839_2_gram37_run0_eq (box22839_2_gram37_run32_eq)

def box22839_2_gram37 : Tree 12 := .close 49 0xa98398a0a940a34080a9a0b6a6b5b095a0546593a083b0439043635260429541a5906490b960b460a640b095a095a35465938093a083985342539143b043604295415341649043903240a398b354a35480939853425395439143904343514051a541
private theorem box22839_2_gram37_checked : box22839_2_gram37.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram35_right = true :=
  Tree.checkToFrom_close_eq box22839_2_gram37_run (by decide +kernel)

def box22839_2_gram35 : Tree 12 := .split 16 0x6593635265936352659391439541439063403240425391439043439043515310 4 5 (147267917889820) box22839_2_gram36 box22839_2_gram37
private theorem box22839_2_gram35_checked : box22839_2_gram35.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram31_right = true :=
  Tree.checkToFrom_split_eq box22839_2_gram35_run box22839_2_gram35_left_eq box22839_2_gram35_right_eq box22839_2_gram36_checked box22839_2_gram37_checked

def box22839_2_gram31 : Tree 12 := .split 5 0xb39663404375a1544051 0 5 (183316780378975) box22839_2_gram32 box22839_2_gram35
private theorem box22839_2_gram31_checked : box22839_2_gram31.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram19_right = true :=
  Tree.checkToFrom_split_eq box22839_2_gram31_run box22839_2_gram31_left_eq box22839_2_gram31_right_eq box22839_2_gram32_checked box22839_2_gram35_checked

def box22839_2_gram19 : Tree 12 := .split 1 0x6490 4 5 (135742263295922) box22839_2_gram20 box22839_2_gram31
private theorem box22839_2_gram19_checked : box22839_2_gram19.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram17_right = true :=
  Tree.checkToFrom_split_eq box22839_2_gram19_run box22839_2_gram19_left_eq box22839_2_gram19_right_eq box22839_2_gram20_checked box22839_2_gram31_checked

def box22839_2_gram17 : Tree 12 := .split 1 0x4051 0 5 (161737369898638) box22839_2_gram18 box22839_2_gram19
theorem box22839_2_gram17_checked : box22839_2_gram17.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box22839_2_gram17_run box22839_2_gram17_left_eq box22839_2_gram17_right_eq box22839_2_gram18_checked box22839_2_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
