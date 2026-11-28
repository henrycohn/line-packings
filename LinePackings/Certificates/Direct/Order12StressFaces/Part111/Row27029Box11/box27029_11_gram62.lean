module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box11.Bounds

/-! # Gram checks for row 27029 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram61_left.bind (run row27029Orientation.signs 8 0xa051a053b430a3b873b8a3b5b043b431))).map Grid.toRows)
private def box27029_11_gram62_run0 : Option (Grid 12) := box27029_11_gram62_run0Rows.map Grid.ofRows
private theorem box27029_11_gram62_run0_eq : (box27029_11_gram61_left.bind (run row27029Orientation.signs 8 0xa051a053b430a3b873b8a3b5b043b431)) = box27029_11_gram62_run0 := by decide +kernel

private theorem box27029_11_gram62_run : box27029_11_gram61_left.bind (run row27029Orientation.signs 8 0xa051a053b430a3b873b8a3b5b043b431) = box27029_11_gram62_run0 :=
  box27029_11_gram62_run0_eq

private def box27029_11_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram62_run0 0 0 1 11 (144977079463405) false).map Grid.toRows)
private def box27029_11_gram62_left : Option (Grid 12) := box27029_11_gram62_leftRows.map Grid.ofRows
private theorem box27029_11_gram62_left_eq : splitChild? row27029Orientation.signs box27029_11_gram62_run0 0 0 1 11 (144977079463405) false = box27029_11_gram62_left := by decide +kernel

private def box27029_11_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram62_run0 0 0 1 11 (144977079463405) true).map Grid.toRows)
private def box27029_11_gram62_right : Option (Grid 12) := box27029_11_gram62_rightRows.map Grid.ofRows
private theorem box27029_11_gram62_right_eq : splitChild? row27029Orientation.signs box27029_11_gram62_run0 0 0 1 11 (144977079463405) true = box27029_11_gram62_right := by decide +kernel

private def box27029_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram62_left.bind (run row27029Orientation.signs 4 0xb4515410a1b550b1))).map Grid.toRows)
private def box27029_11_gram63_run0 : Option (Grid 12) := box27029_11_gram63_run0Rows.map Grid.ofRows
private theorem box27029_11_gram63_run0_eq : (box27029_11_gram62_left.bind (run row27029Orientation.signs 4 0xb4515410a1b550b1)) = box27029_11_gram63_run0 := by decide +kernel

private theorem box27029_11_gram63_run : box27029_11_gram62_left.bind (run row27029Orientation.signs 4 0xb4515410a1b550b1) = box27029_11_gram63_run0 :=
  box27029_11_gram63_run0_eq

private def box27029_11_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram63_run0 0 0 3 11 (-63154046175193) false).map Grid.toRows)
private def box27029_11_gram63_left : Option (Grid 12) := box27029_11_gram63_leftRows.map Grid.ofRows
private theorem box27029_11_gram63_left_eq : splitChild? row27029Orientation.signs box27029_11_gram63_run0 0 0 3 11 (-63154046175193) false = box27029_11_gram63_left := by decide +kernel

private def box27029_11_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram63_run0 0 0 3 11 (-63154046175193) true).map Grid.toRows)
private def box27029_11_gram63_right : Option (Grid 12) := box27029_11_gram63_rightRows.map Grid.ofRows
private theorem box27029_11_gram63_right_eq : splitChild? row27029Orientation.signs box27029_11_gram63_run0 0 0 3 11 (-63154046175193) true = box27029_11_gram63_right := by decide +kernel

private def box27029_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram63_left.bind (run row27029Orientation.signs 23 0xba43b47174baa3b874a5ba75a4b3b78373a5a3b4a4b3a341a4b3b4515410748350b1a4b0a3b873b884b3b043b431))).map Grid.toRows)
private def box27029_11_gram64_run0 : Option (Grid 12) := box27029_11_gram64_run0Rows.map Grid.ofRows
private theorem box27029_11_gram64_run0_eq : (box27029_11_gram63_left.bind (run row27029Orientation.signs 23 0xba43b47174baa3b874a5ba75a4b3b78373a5a3b4a4b3a341a4b3b4515410748350b1a4b0a3b873b884b3b043b431)) = box27029_11_gram64_run0 := by decide +kernel

private theorem box27029_11_gram64_run : box27029_11_gram63_left.bind (run row27029Orientation.signs 23 0xba43b47174baa3b874a5ba75a4b3b78373a5a3b4a4b3a341a4b3b4515410748350b1a4b0a3b873b884b3b043b431) = box27029_11_gram64_run0 :=
  box27029_11_gram64_run0_eq

def box27029_11_gram64 : Tree 12 := .close 23 0xba43b47174baa3b874a5ba75a4b3b78373a5a3b4a4b3a341a4b3b4515410748350b1a4b0a3b873b884b3b043b431
private theorem box27029_11_gram64_checked : box27029_11_gram64.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram63_left = true :=
  Tree.checkToFrom_close_eq box27029_11_gram64_run (by decide +kernel)

private def box27029_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram63_right.bind (run row27029Orientation.signs 7 0x541050b1a4b0a3b8b053b043b431))).map Grid.toRows)
private def box27029_11_gram65_run0 : Option (Grid 12) := box27029_11_gram65_run0Rows.map Grid.ofRows
private theorem box27029_11_gram65_run0_eq : (box27029_11_gram63_right.bind (run row27029Orientation.signs 7 0x541050b1a4b0a3b8b053b043b431)) = box27029_11_gram65_run0 := by decide +kernel

private theorem box27029_11_gram65_run : box27029_11_gram63_right.bind (run row27029Orientation.signs 7 0x541050b1a4b0a3b8b053b043b431) = box27029_11_gram65_run0 :=
  box27029_11_gram65_run0_eq

private def box27029_11_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram65_run0 0 0 1 11 (134436407037021) false).map Grid.toRows)
private def box27029_11_gram65_left : Option (Grid 12) := box27029_11_gram65_leftRows.map Grid.ofRows
private theorem box27029_11_gram65_left_eq : splitChild? row27029Orientation.signs box27029_11_gram65_run0 0 0 1 11 (134436407037021) false = box27029_11_gram65_left := by decide +kernel

private def box27029_11_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram65_run0 0 0 1 11 (134436407037021) true).map Grid.toRows)
private def box27029_11_gram65_right : Option (Grid 12) := box27029_11_gram65_rightRows.map Grid.ofRows
private theorem box27029_11_gram65_right_eq : splitChild? row27029Orientation.signs box27029_11_gram65_run0 0 0 1 11 (134436407037021) true = box27029_11_gram65_right := by decide +kernel

private def box27029_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram65_left.bind (run row27029Orientation.signs 32 0x642064a942b6a6b3b2536372763276b14250325073ba64a953b8b7a885a763b460b4a6946174a8b3a6b3a4b385ba74ba64a9a3b8a3b4a8b3a6b3a4b3635252a7ba75b783a2536372748174b874a573a5a3b4a4b384b342b3428354b1a341b4313250b4105410a4b384b3b25376b153b150b1b451b031))).map Grid.toRows)
private def box27029_11_gram66_run0 : Option (Grid 12) := box27029_11_gram66_run0Rows.map Grid.ofRows
private theorem box27029_11_gram66_run0_eq : (box27029_11_gram65_left.bind (run row27029Orientation.signs 32 0x642064a942b6a6b3b2536372763276b14250325073ba64a953b8b7a885a763b460b4a6946174a8b3a6b3a4b385ba74ba64a9a3b8a3b4a8b3a6b3a4b3635252a7ba75b783a2536372748174b874a573a5a3b4a4b384b342b3428354b1a341b4313250b4105410a4b384b3b25376b153b150b1b451b031)) = box27029_11_gram66_run0 := by decide +kernel

private def box27029_11_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram66_run0.bind (run row27029Orientation.signs 27 0x642064a942b6a6b3b2536372763276b14250325073ba64a953b8b7a885a763b460b4a6946174a8b3a6b3a4b385ba74ba64a9a3b8a3b4))).map Grid.toRows)
private def box27029_11_gram66_run32 : Option (Grid 12) := box27029_11_gram66_run32Rows.map Grid.ofRows
private theorem box27029_11_gram66_run32_eq : (box27029_11_gram66_run0.bind (run row27029Orientation.signs 27 0x642064a942b6a6b3b2536372763276b14250325073ba64a953b8b7a885a763b460b4a6946174a8b3a6b3a4b385ba74ba64a9a3b8a3b4)) = box27029_11_gram66_run32 := by decide +kernel

private theorem box27029_11_gram66_run : box27029_11_gram65_left.bind (run row27029Orientation.signs 59 0x642064a942b6a6b3b2536372763276b14250325073ba64a953b8b7a885a763b460b4a6946174a8b3a6b3a4b385ba74ba64a9a3b8a3b4a8b3a6b3a4b3635252a7ba75b783a2536372748174b874a573a5a3b4a4b384b342b3428354b1a341b4313250b4105410a4b384b3b25376b153b150b1b451b031) = box27029_11_gram66_run32 :=
  run_from_eq row27029Orientation.signs 32 27 0x642064a942b6a6b3b2536372763276b14250325073ba64a953b8b7a885a763b460b4a6946174a8b3a6b3a4b385ba74ba64a9a3b8a3b4a8b3a6b3a4b3635252a7ba75b783a2536372748174b874a573a5a3b4a4b384b342b3428354b1a341b4313250b4105410a4b384b3b25376b153b150b1b451b031 box27029_11_gram66_run0_eq (box27029_11_gram66_run32_eq)

def box27029_11_gram66 : Tree 12 := .close 59 0x642064a942b6a6b3b2536372763276b14250325073ba64a953b8b7a885a763b460b4a6946174a8b3a6b3a4b385ba74ba64a9a3b8a3b4a8b3a6b3a4b3635252a7ba75b783a2536372748174b874a573a5a3b4a4b384b342b3428354b1a341b4313250b4105410a4b384b3b25376b153b150b1b451b031
private theorem box27029_11_gram66_checked : box27029_11_gram66.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram65_left = true :=
  Tree.checkToFrom_close_eq box27029_11_gram66_run (by decide +kernel)

private def box27029_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram65_right.bind (run row27029Orientation.signs 31 0xa32032a7a3b4a0b4a253a072b4717041743174ba73b852a771b574a5ba75a4b3b783a25373a5a3b4b451a34132505410a4b350b1b781b451b051b431b031))).map Grid.toRows)
private def box27029_11_gram67_run0 : Option (Grid 12) := box27029_11_gram67_run0Rows.map Grid.ofRows
private theorem box27029_11_gram67_run0_eq : (box27029_11_gram65_right.bind (run row27029Orientation.signs 31 0xa32032a7a3b4a0b4a253a072b4717041743174ba73b852a771b574a5ba75a4b3b783a25373a5a3b4b451a34132505410a4b350b1b781b451b051b431b031)) = box27029_11_gram67_run0 := by decide +kernel

private theorem box27029_11_gram67_run : box27029_11_gram65_right.bind (run row27029Orientation.signs 31 0xa32032a7a3b4a0b4a253a072b4717041743174ba73b852a771b574a5ba75a4b3b783a25373a5a3b4b451a34132505410a4b350b1b781b451b051b431b031) = box27029_11_gram67_run0 :=
  box27029_11_gram67_run0_eq

def box27029_11_gram67 : Tree 12 := .close 31 0xa32032a7a3b4a0b4a253a072b4717041743174ba73b852a771b574a5ba75a4b3b783a25373a5a3b4b451a34132505410a4b350b1b781b451b051b431b031
private theorem box27029_11_gram67_checked : box27029_11_gram67.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram65_right = true :=
  Tree.checkToFrom_close_eq box27029_11_gram67_run (by decide +kernel)

def box27029_11_gram65 : Tree 12 := .split 7 0x541050b1a4b0a3b8b053b043b431 1 11 (134436407037021) box27029_11_gram66 box27029_11_gram67
private theorem box27029_11_gram65_checked : box27029_11_gram65.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram63_right = true :=
  Tree.checkToFrom_split_eq box27029_11_gram65_run box27029_11_gram65_left_eq box27029_11_gram65_right_eq box27029_11_gram66_checked box27029_11_gram67_checked

def box27029_11_gram63 : Tree 12 := .split 4 0xb4515410a1b550b1 3 11 (-63154046175193) box27029_11_gram64 box27029_11_gram65
private theorem box27029_11_gram63_checked : box27029_11_gram63.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram62_left = true :=
  Tree.checkToFrom_split_eq box27029_11_gram63_run box27029_11_gram63_left_eq box27029_11_gram63_right_eq box27029_11_gram64_checked box27029_11_gram65_checked

private def box27029_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram62_right.bind (run row27029Orientation.signs 26 0x32a773a5a3b4a253b4a03250a3b4a072b4517031a4b054b0a2b0a35073b871b570b5b275a0b450b1b781b051b431b031a4b0b410))).map Grid.toRows)
private def box27029_11_gram68_run0 : Option (Grid 12) := box27029_11_gram68_run0Rows.map Grid.ofRows
private theorem box27029_11_gram68_run0_eq : (box27029_11_gram62_right.bind (run row27029Orientation.signs 26 0x32a773a5a3b4a253b4a03250a3b4a072b4517031a4b054b0a2b0a35073b871b570b5b275a0b450b1b781b051b431b031a4b0b410)) = box27029_11_gram68_run0 := by decide +kernel

private theorem box27029_11_gram68_run : box27029_11_gram62_right.bind (run row27029Orientation.signs 26 0x32a773a5a3b4a253b4a03250a3b4a072b4517031a4b054b0a2b0a35073b871b570b5b275a0b450b1b781b051b431b031a4b0b410) = box27029_11_gram68_run0 :=
  box27029_11_gram68_run0_eq

def box27029_11_gram68 : Tree 12 := .close 26 0x32a773a5a3b4a253b4a03250a3b4a072b4517031a4b054b0a2b0a35073b871b570b5b275a0b450b1b781b051b431b031a4b0b410
private theorem box27029_11_gram68_checked : box27029_11_gram68.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram62_right = true :=
  Tree.checkToFrom_close_eq box27029_11_gram68_run (by decide +kernel)

def box27029_11_gram62 : Tree 12 := .split 8 0xa051a053b430a3b873b8a3b5b043b431 1 11 (144977079463405) box27029_11_gram63 box27029_11_gram68
theorem box27029_11_gram62_checked : box27029_11_gram62.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram61_left = true :=
  Tree.checkToFrom_split_eq box27029_11_gram62_run box27029_11_gram62_left_eq box27029_11_gram62_right_eq box27029_11_gram63_checked box27029_11_gram68_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
