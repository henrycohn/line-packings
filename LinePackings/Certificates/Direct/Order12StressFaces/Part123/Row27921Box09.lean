module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27921Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27921Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27921 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27921_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27921Pattern row27921Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27921_9_start : Option (Grid 12) := box27921_9_startRows.map Grid.ofRows
private theorem box27921_9_start_eq : (some (angleStart row27921Pattern row27921Cuts (208959985835573, 209329421742506))) = box27921_9_start := by decide +kernel

private def box27921_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_9_start.bind (run row27921Orientation.signs 8 0x548163b8b19885b38593b093b1526152))).map Grid.toRows)
private def box27921_9_gram0_run0 : Option (Grid 12) := box27921_9_gram0_run0Rows.map Grid.ofRows
private theorem box27921_9_gram0_run0_eq : (box27921_9_start.bind (run row27921Orientation.signs 8 0x548163b8b19885b38593b093b1526152)) = box27921_9_gram0_run0 := by decide +kernel

private theorem box27921_9_gram0_run : box27921_9_start.bind (run row27921Orientation.signs 8 0x548163b8b19885b38593b093b1526152) = box27921_9_gram0_run0 :=
  box27921_9_gram0_run0_eq

private def box27921_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_9_gram0_run0 0 0 1 11 (103092474057217) false).map Grid.toRows)
private def box27921_9_gram0_left : Option (Grid 12) := box27921_9_gram0_leftRows.map Grid.ofRows
private theorem box27921_9_gram0_left_eq : splitChild? row27921Orientation.signs box27921_9_gram0_run0 0 0 1 11 (103092474057217) false = box27921_9_gram0_left := by decide +kernel

private def box27921_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_9_gram0_run0 0 0 1 11 (103092474057217) true).map Grid.toRows)
private def box27921_9_gram0_right : Option (Grid 12) := box27921_9_gram0_rightRows.map Grid.ofRows
private theorem box27921_9_gram0_right_eq : splitChild? row27921Orientation.signs box27921_9_gram0_run0 0 0 1 11 (103092474057217) true = box27921_9_gram0_right := by decide +kernel

private def box27921_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_9_gram0_left.bind (run row27921Orientation.signs 3 0x91b821b581b3))).map Grid.toRows)
private def box27921_9_gram1_run0 : Option (Grid 12) := box27921_9_gram1_run0Rows.map Grid.ofRows
private theorem box27921_9_gram1_run0_eq : (box27921_9_gram0_left.bind (run row27921Orientation.signs 3 0x91b821b581b3)) = box27921_9_gram1_run0 := by decide +kernel

private theorem box27921_9_gram1_run : box27921_9_gram0_left.bind (run row27921Orientation.signs 3 0x91b821b581b3) = box27921_9_gram1_run0 :=
  box27921_9_gram1_run0_eq

private def box27921_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_9_gram1_run0 0 0 1 11 (74962332405096) false).map Grid.toRows)
private def box27921_9_gram1_left : Option (Grid 12) := box27921_9_gram1_leftRows.map Grid.ofRows
private theorem box27921_9_gram1_left_eq : splitChild? row27921Orientation.signs box27921_9_gram1_run0 0 0 1 11 (74962332405096) false = box27921_9_gram1_left := by decide +kernel

private def box27921_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_9_gram1_run0 0 0 1 11 (74962332405096) true).map Grid.toRows)
private def box27921_9_gram1_right : Option (Grid 12) := box27921_9_gram1_rightRows.map Grid.ofRows
private theorem box27921_9_gram1_right_eq : splitChild? row27921Orientation.signs box27921_9_gram1_run0 0 0 1 11 (74962332405096) true = box27921_9_gram1_right := by decide +kernel

private def box27921_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_9_gram1_left.bind (run row27921Orientation.signs 20 0xb062603263b132b160b1b261b051502161b021b0b210321061a821b5a18481b3b251b051b0315021))).map Grid.toRows)
private def box27921_9_gram2_run0 : Option (Grid 12) := box27921_9_gram2_run0Rows.map Grid.ofRows
private theorem box27921_9_gram2_run0_eq : (box27921_9_gram1_left.bind (run row27921Orientation.signs 20 0xb062603263b132b160b1b261b051502161b021b0b210321061a821b5a18481b3b251b051b0315021)) = box27921_9_gram2_run0 := by decide +kernel

private theorem box27921_9_gram2_run : box27921_9_gram1_left.bind (run row27921Orientation.signs 20 0xb062603263b132b160b1b261b051502161b021b0b210321061a821b5a18481b3b251b051b0315021) = box27921_9_gram2_run0 :=
  box27921_9_gram2_run0_eq

def box27921_9_gram2 : Tree 12 := .close 20 0xb062603263b132b160b1b261b051502161b021b0b210321061a821b5a18481b3b251b051b0315021
private theorem box27921_9_gram2_checked : box27921_9_gram2.checkToFrom row27921Orientation.signs (fun _ => false) box27921_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box27921_9_gram2_run (by decide +kernel)

private def box27921_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_9_gram1_right.bind (run row27921Orientation.signs 10 0x54b861a871b5b795a18481b3b253b481b451b031))).map Grid.toRows)
private def box27921_9_gram3_run0 : Option (Grid 12) := box27921_9_gram3_run0Rows.map Grid.ofRows
private theorem box27921_9_gram3_run0_eq : (box27921_9_gram1_right.bind (run row27921Orientation.signs 10 0x54b861a871b5b795a18481b3b253b481b451b031)) = box27921_9_gram3_run0 := by decide +kernel

private theorem box27921_9_gram3_run : box27921_9_gram1_right.bind (run row27921Orientation.signs 10 0x54b861a871b5b795a18481b3b253b481b451b031) = box27921_9_gram3_run0 :=
  box27921_9_gram3_run0_eq

private def box27921_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_9_gram3_run0 0 0 1 11 (89027403231156) false).map Grid.toRows)
private def box27921_9_gram3_left : Option (Grid 12) := box27921_9_gram3_leftRows.map Grid.ofRows
private theorem box27921_9_gram3_left_eq : splitChild? row27921Orientation.signs box27921_9_gram3_run0 0 0 1 11 (89027403231156) false = box27921_9_gram3_left := by decide +kernel

private def box27921_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_9_gram3_run0 0 0 1 11 (89027403231156) true).map Grid.toRows)
private def box27921_9_gram3_right : Option (Grid 12) := box27921_9_gram3_rightRows.map Grid.ofRows
private theorem box27921_9_gram3_right_eq : splitChild? row27921Orientation.signs box27921_9_gram3_run0 0 0 1 11 (89027403231156) true = box27921_9_gram3_right := by decide +kernel

private def box27921_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_9_gram3_left.bind (run row27921Orientation.signs 14 0xb16261b021b0b21061a8a18481b3b25353b132b160b1b251b03121b0))).map Grid.toRows)
private def box27921_9_gram4_run0 : Option (Grid 12) := box27921_9_gram4_run0Rows.map Grid.ofRows
private theorem box27921_9_gram4_run0_eq : (box27921_9_gram3_left.bind (run row27921Orientation.signs 14 0xb16261b021b0b21061a8a18481b3b25353b132b160b1b251b03121b0)) = box27921_9_gram4_run0 := by decide +kernel

private theorem box27921_9_gram4_run : box27921_9_gram3_left.bind (run row27921Orientation.signs 14 0xb16261b021b0b21061a8a18481b3b25353b132b160b1b251b03121b0) = box27921_9_gram4_run0 :=
  box27921_9_gram4_run0_eq

def box27921_9_gram4 : Tree 12 := .close 14 0xb16261b021b0b21061a8a18481b3b25353b132b160b1b251b03121b0
private theorem box27921_9_gram4_checked : box27921_9_gram4.checkToFrom row27921Orientation.signs (fun _ => false) box27921_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box27921_9_gram4_run (by decide +kernel)

private def box27921_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_9_gram3_right.bind (run row27921Orientation.signs 32 0x21a9a2b692b6b2a696b4a18496b3ba63b2539253a89194a0a190ba4063203210a3b964a8528782a692a586b463b4a06232b1a891a0919681a281827121b064a8b2a682a6a3957195ba84a184a574a06254b1a891a791a2818271903161b021b097b894b843b8b7957195b785a18495b385b391b381b3b25384b153b160b140b1ba81b481b451b031))).map Grid.toRows)
private def box27921_9_gram5_run0 : Option (Grid 12) := box27921_9_gram5_run0Rows.map Grid.ofRows
private theorem box27921_9_gram5_run0_eq : (box27921_9_gram3_right.bind (run row27921Orientation.signs 32 0x21a9a2b692b6b2a696b4a18496b3ba63b2539253a89194a0a190ba4063203210a3b964a8528782a692a586b463b4a06232b1a891a0919681a281827121b064a8b2a682a6a3957195ba84a184a574a06254b1a891a791a2818271903161b021b097b894b843b8b7957195b785a18495b385b391b381b3b25384b153b160b140b1ba81b481b451b031)) = box27921_9_gram5_run0 := by decide +kernel

private def box27921_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_9_gram5_run0.bind (run row27921Orientation.signs 32 0x21a9a2b692b6b2a696b4a18496b3ba63b2539253a89194a0a190ba4063203210a3b964a8528782a692a586b463b4a06232b1a891a0919681a281827121b064a8b2a682a6a3957195))).map Grid.toRows)
private def box27921_9_gram5_run32 : Option (Grid 12) := box27921_9_gram5_run32Rows.map Grid.ofRows
private theorem box27921_9_gram5_run32_eq : (box27921_9_gram5_run0.bind (run row27921Orientation.signs 32 0x21a9a2b692b6b2a696b4a18496b3ba63b2539253a89194a0a190ba4063203210a3b964a8528782a692a586b463b4a06232b1a891a0919681a281827121b064a8b2a682a6a3957195)) = box27921_9_gram5_run32 := by decide +kernel

private def box27921_9_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_9_gram5_run32.bind (run row27921Orientation.signs 4 0x21a9a2b692b6b2a6))).map Grid.toRows)
private def box27921_9_gram5_run64 : Option (Grid 12) := box27921_9_gram5_run64Rows.map Grid.ofRows
private theorem box27921_9_gram5_run64_eq : (box27921_9_gram5_run32.bind (run row27921Orientation.signs 4 0x21a9a2b692b6b2a6)) = box27921_9_gram5_run64 := by decide +kernel

private theorem box27921_9_gram5_run : box27921_9_gram3_right.bind (run row27921Orientation.signs 68 0x21a9a2b692b6b2a696b4a18496b3ba63b2539253a89194a0a190ba4063203210a3b964a8528782a692a586b463b4a06232b1a891a0919681a281827121b064a8b2a682a6a3957195ba84a184a574a06254b1a891a791a2818271903161b021b097b894b843b8b7957195b785a18495b385b391b381b3b25384b153b160b140b1ba81b481b451b031) = box27921_9_gram5_run64 :=
  run_from_eq row27921Orientation.signs 32 36 0x21a9a2b692b6b2a696b4a18496b3ba63b2539253a89194a0a190ba4063203210a3b964a8528782a692a586b463b4a06232b1a891a0919681a281827121b064a8b2a682a6a3957195ba84a184a574a06254b1a891a791a2818271903161b021b097b894b843b8b7957195b785a18495b385b391b381b3b25384b153b160b140b1ba81b481b451b031 box27921_9_gram5_run0_eq (run_from_eq row27921Orientation.signs 32 4 0x21a9a2b692b6b2a696b4a18496b3ba63b2539253a89194a0a190ba4063203210a3b964a8528782a692a586b463b4a06232b1a891a0919681a281827121b064a8b2a682a6a3957195 box27921_9_gram5_run32_eq (box27921_9_gram5_run64_eq))

def box27921_9_gram5 : Tree 12 := .close 68 0x21a9a2b692b6b2a696b4a18496b3ba63b2539253a89194a0a190ba4063203210a3b964a8528782a692a586b463b4a06232b1a891a0919681a281827121b064a8b2a682a6a3957195ba84a184a574a06254b1a891a791a2818271903161b021b097b894b843b8b7957195b785a18495b385b391b381b3b25384b153b160b140b1ba81b481b451b031
private theorem box27921_9_gram5_checked : box27921_9_gram5.checkToFrom row27921Orientation.signs (fun _ => false) box27921_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box27921_9_gram5_run (by decide +kernel)

def box27921_9_gram3 : Tree 12 := .split 10 0x54b861a871b5b795a18481b3b253b481b451b031 1 11 (89027403231156) box27921_9_gram4 box27921_9_gram5
private theorem box27921_9_gram3_checked : box27921_9_gram3.checkToFrom row27921Orientation.signs (fun _ => false) box27921_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27921_9_gram3_run box27921_9_gram3_left_eq box27921_9_gram3_right_eq box27921_9_gram4_checked box27921_9_gram5_checked

def box27921_9_gram1 : Tree 12 := .split 3 0x91b821b581b3 1 11 (74962332405096) box27921_9_gram2 box27921_9_gram3
private theorem box27921_9_gram1_checked : box27921_9_gram1.checkToFrom row27921Orientation.signs (fun _ => false) box27921_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27921_9_gram1_run box27921_9_gram1_left_eq box27921_9_gram1_right_eq box27921_9_gram2_checked box27921_9_gram3_checked

private def box27921_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_9_gram0_right.bind (run row27921Orientation.signs 32 0x3120219771b592a532a5a395a57495b3a253a791a591b78154715341325097b843b8528771b5a395a195b4759175a784a184a574715495b385b384b143b1a7915091b7815471b451b741534197b843b882a671b5b475917581b4a194a784b184a184715495b394b3a253925384b143b1b7815471b451b74153413250a3b997b894b843b871b5a395917571b4ba84a584b184a57484b143b15091b781a781b4815471b451b74171b5917581b471b4b184a18495b385b390838091b781b4515341321097b843b871b4b18480b39083b04343b18091b781b4815471b451b74143b871b581b471b4b18480b3b043b45154b843b8b18491b3b781b481b451))).map Grid.toRows)
private def box27921_9_gram6_run0 : Option (Grid 12) := box27921_9_gram6_run0Rows.map Grid.ofRows
private theorem box27921_9_gram6_run0_eq : (box27921_9_gram0_right.bind (run row27921Orientation.signs 32 0x3120219771b592a532a5a395a57495b3a253a791a591b78154715341325097b843b8528771b5a395a195b4759175a784a184a574715495b385b384b143b1a7915091b7815471b451b741534197b843b882a671b5b475917581b4a194a784b184a184715495b394b3a253925384b143b1b7815471b451b74153413250a3b997b894b843b871b5a395917571b4ba84a584b184a57484b143b15091b781a781b4815471b451b74171b5917581b471b4b184a18495b385b390838091b781b4515341321097b843b871b4b18480b39083b04343b18091b781b4815471b451b74143b871b581b471b4b18480b3b043b45154b843b8b18491b3b781b481b451)) = box27921_9_gram6_run0 := by decide +kernel

private def box27921_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_9_gram6_run0.bind (run row27921Orientation.signs 32 0x3120219771b592a532a5a395a57495b3a253a791a591b78154715341325097b843b8528771b5a395a195b4759175a784a184a574715495b385b384b143b1a7915091b7815471b451b741534197b843b882a671b5b475917581b4a194a784b184a184715495b394b3a253925384b143b1b7815471b451b74153413250a3b997b894b843b871b5a395917571b4ba84a584b184a57484b143b15091b781a781b4815471b451b74171b5917581b471b4b184a18495b385b390838091b781))).map Grid.toRows)
private def box27921_9_gram6_run32 : Option (Grid 12) := box27921_9_gram6_run32Rows.map Grid.ofRows
private theorem box27921_9_gram6_run32_eq : (box27921_9_gram6_run0.bind (run row27921Orientation.signs 32 0x3120219771b592a532a5a395a57495b3a253a791a591b78154715341325097b843b8528771b5a395a195b4759175a784a184a574715495b385b384b143b1a7915091b7815471b451b741534197b843b882a671b5b475917581b4a194a784b184a184715495b394b3a253925384b143b1b7815471b451b74153413250a3b997b894b843b871b5a395917571b4ba84a584b184a57484b143b15091b781a781b4815471b451b74171b5917581b471b4b184a18495b385b390838091b781)) = box27921_9_gram6_run32 := by decide +kernel

private def box27921_9_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_9_gram6_run32.bind (run row27921Orientation.signs 32 0x3120219771b592a532a5a395a57495b3a253a791a591b78154715341325097b843b8528771b5a395a195b4759175a784a184a574715495b385b384b143b1a7915091b7815471b451b741534197b843b882a671b5b475917581b4a194a784b184a184715495b394b3a253925384b143b1b7815471b451b74153413250))).map Grid.toRows)
private def box27921_9_gram6_run64 : Option (Grid 12) := box27921_9_gram6_run64Rows.map Grid.ofRows
private theorem box27921_9_gram6_run64_eq : (box27921_9_gram6_run32.bind (run row27921Orientation.signs 32 0x3120219771b592a532a5a395a57495b3a253a791a591b78154715341325097b843b8528771b5a395a195b4759175a784a184a574715495b385b384b143b1a7915091b7815471b451b741534197b843b882a671b5b475917581b4a194a784b184a184715495b394b3a253925384b143b1b7815471b451b74153413250)) = box27921_9_gram6_run64 := by decide +kernel

private def box27921_9_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_9_gram6_run64.bind (run row27921Orientation.signs 30 0x3120219771b592a532a5a395a57495b3a253a791a591b78154715341325097b843b8528771b5a395a195b4759175a784a184a574715495b385b384b1))).map Grid.toRows)
private def box27921_9_gram6_run96 : Option (Grid 12) := box27921_9_gram6_run96Rows.map Grid.ofRows
private theorem box27921_9_gram6_run96_eq : (box27921_9_gram6_run64.bind (run row27921Orientation.signs 30 0x3120219771b592a532a5a395a57495b3a253a791a591b78154715341325097b843b8528771b5a395a195b4759175a784a184a574715495b385b384b1)) = box27921_9_gram6_run96 := by decide +kernel

private theorem box27921_9_gram6_run : box27921_9_gram0_right.bind (run row27921Orientation.signs 126 0x3120219771b592a532a5a395a57495b3a253a791a591b78154715341325097b843b8528771b5a395a195b4759175a784a184a574715495b385b384b143b1a7915091b7815471b451b741534197b843b882a671b5b475917581b4a194a784b184a184715495b394b3a253925384b143b1b7815471b451b74153413250a3b997b894b843b871b5a395917571b4ba84a584b184a57484b143b15091b781a781b4815471b451b74171b5917581b471b4b184a18495b385b390838091b781b4515341321097b843b871b4b18480b39083b04343b18091b781b4815471b451b74143b871b581b471b4b18480b3b043b45154b843b8b18491b3b781b481b451) = box27921_9_gram6_run96 :=
  run_from_eq row27921Orientation.signs 32 94 0x3120219771b592a532a5a395a57495b3a253a791a591b78154715341325097b843b8528771b5a395a195b4759175a784a184a574715495b385b384b143b1a7915091b7815471b451b741534197b843b882a671b5b475917581b4a194a784b184a184715495b394b3a253925384b143b1b7815471b451b74153413250a3b997b894b843b871b5a395917571b4ba84a584b184a57484b143b15091b781a781b4815471b451b74171b5917581b471b4b184a18495b385b390838091b781b4515341321097b843b871b4b18480b39083b04343b18091b781b4815471b451b74143b871b581b471b4b18480b3b043b45154b843b8b18491b3b781b481b451 box27921_9_gram6_run0_eq (run_from_eq row27921Orientation.signs 32 62 0x3120219771b592a532a5a395a57495b3a253a791a591b78154715341325097b843b8528771b5a395a195b4759175a784a184a574715495b385b384b143b1a7915091b7815471b451b741534197b843b882a671b5b475917581b4a194a784b184a184715495b394b3a253925384b143b1b7815471b451b74153413250a3b997b894b843b871b5a395917571b4ba84a584b184a57484b143b15091b781a781b4815471b451b74171b5917581b471b4b184a18495b385b390838091b781 box27921_9_gram6_run32_eq (run_from_eq row27921Orientation.signs 32 30 0x3120219771b592a532a5a395a57495b3a253a791a591b78154715341325097b843b8528771b5a395a195b4759175a784a184a574715495b385b384b143b1a7915091b7815471b451b741534197b843b882a671b5b475917581b4a194a784b184a184715495b394b3a253925384b143b1b7815471b451b74153413250 box27921_9_gram6_run64_eq (box27921_9_gram6_run96_eq)))

def box27921_9_gram6 : Tree 12 := .close 126 0x3120219771b592a532a5a395a57495b3a253a791a591b78154715341325097b843b8528771b5a395a195b4759175a784a184a574715495b385b384b143b1a7915091b7815471b451b741534197b843b882a671b5b475917581b4a194a784b184a184715495b394b3a253925384b143b1b7815471b451b74153413250a3b997b894b843b871b5a395917571b4ba84a584b184a57484b143b15091b781a781b4815471b451b74171b5917581b471b4b184a18495b385b390838091b781b4515341321097b843b871b4b18480b39083b04343b18091b781b4815471b451b74143b871b581b471b4b18480b3b043b45154b843b8b18491b3b781b481b451
private theorem box27921_9_gram6_checked : box27921_9_gram6.checkToFrom row27921Orientation.signs (fun _ => false) box27921_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box27921_9_gram6_run (by decide +kernel)

def box27921_9_gram0 : Tree 12 := .split 8 0x548163b8b19885b38593b093b1526152 1 11 (103092474057217) box27921_9_gram1 box27921_9_gram6
private theorem box27921_9_gram0_checked : box27921_9_gram0.checkToFrom row27921Orientation.signs (fun _ => false) box27921_9_start = true :=
  Tree.checkToFrom_split_eq box27921_9_gram0_run box27921_9_gram0_left_eq box27921_9_gram0_right_eq box27921_9_gram1_checked box27921_9_gram6_checked

def box27921_9 : CoherenceTree 12 := .box box27921_9_gram0

theorem box27921_9_checked : box27921_9.withAngles row27921Pattern row27921Orientation.signs row27921Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27921Pattern) (s := row27921Orientation.signs) (cuts := row27921Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27921_9_gram0)
    box27921_9_start_eq box27921_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
