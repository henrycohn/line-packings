module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27971Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27971Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27971 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27971_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27971Pattern row27971Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27971_9_start : Option (Grid 12) := box27971_9_startRows.map Grid.ofRows
private theorem box27971_9_start_eq : (some (angleStart row27971Pattern row27971Cuts (208221114021707, 208590549928640))) = box27971_9_start := by decide +kernel

private def box27971_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_9_start.bind (run row27971Orientation.signs 13 0x21303210213032102130321063b861b8b198b2868593b0938271))).map Grid.toRows)
private def box27971_9_gram0_run0 : Option (Grid 12) := box27971_9_gram0_run0Rows.map Grid.ofRows
private theorem box27971_9_gram0_run0_eq : (box27971_9_start.bind (run row27971Orientation.signs 13 0x21303210213032102130321063b861b8b198b2868593b0938271)) = box27971_9_gram0_run0 := by decide +kernel

private theorem box27971_9_gram0_run : box27971_9_start.bind (run row27971Orientation.signs 13 0x21303210213032102130321063b861b8b198b2868593b0938271) = box27971_9_gram0_run0 :=
  box27971_9_gram0_run0_eq

private def box27971_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_9_gram0_run0 0 0 1 11 (94364686109110) false).map Grid.toRows)
private def box27971_9_gram0_left : Option (Grid 12) := box27971_9_gram0_leftRows.map Grid.ofRows
private theorem box27971_9_gram0_left_eq : splitChild? row27971Orientation.signs box27971_9_gram0_run0 0 0 1 11 (94364686109110) false = box27971_9_gram0_left := by decide +kernel

private def box27971_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_9_gram0_run0 0 0 1 11 (94364686109110) true).map Grid.toRows)
private def box27971_9_gram0_right : Option (Grid 12) := box27971_9_gram0_rightRows.map Grid.ofRows
private theorem box27971_9_gram0_right_eq : splitChild? row27971Orientation.signs box27971_9_gram0_run0 0 0 1 11 (94364686109110) true = box27971_9_gram0_right := by decide +kernel

private def box27971_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_9_gram0_left.bind (run row27971Orientation.signs 2 0x91b881b3))).map Grid.toRows)
private def box27971_9_gram1_run0 : Option (Grid 12) := box27971_9_gram1_run0Rows.map Grid.ofRows
private theorem box27971_9_gram1_run0_eq : (box27971_9_gram0_left.bind (run row27971Orientation.signs 2 0x91b881b3)) = box27971_9_gram1_run0 := by decide +kernel

private theorem box27971_9_gram1_run : box27971_9_gram0_left.bind (run row27971Orientation.signs 2 0x91b881b3) = box27971_9_gram1_run0 :=
  box27971_9_gram1_run0_eq

private def box27971_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_9_gram1_run0 0 0 1 11 (60476423796784) false).map Grid.toRows)
private def box27971_9_gram1_left : Option (Grid 12) := box27971_9_gram1_leftRows.map Grid.ofRows
private theorem box27971_9_gram1_left_eq : splitChild? row27971Orientation.signs box27971_9_gram1_run0 0 0 1 11 (60476423796784) false = box27971_9_gram1_left := by decide +kernel

private def box27971_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_9_gram1_run0 0 0 1 11 (60476423796784) true).map Grid.toRows)
private def box27971_9_gram1_right : Option (Grid 12) := box27971_9_gram1_rightRows.map Grid.ofRows
private theorem box27971_9_gram1_right_eq : splitChild? row27971Orientation.signs box27971_9_gram1_run0 0 0 1 11 (60476423796784) true = box27971_9_gram1_right := by decide +kernel

private def box27971_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_9_gram1_left.bind (run row27971Orientation.signs 32 0x2163618263726172763232b176818271b2618261762121306320321032b671b4637232b1b7817681b26161802180b210321073b871b482b3b45343b132b1b7816081b26180312180b210321061a871b482b38193b45343b14391b78161b021b0b210a19591b381b380b3b451b031))).map Grid.toRows)
private def box27971_9_gram2_run0 : Option (Grid 12) := box27971_9_gram2_run0Rows.map Grid.ofRows
private theorem box27971_9_gram2_run0_eq : (box27971_9_gram1_left.bind (run row27971Orientation.signs 32 0x2163618263726172763232b176818271b2618261762121306320321032b671b4637232b1b7817681b26161802180b210321073b871b482b3b45343b132b1b7816081b26180312180b210321061a871b482b38193b45343b14391b78161b021b0b210a19591b381b380b3b451b031)) = box27971_9_gram2_run0 := by decide +kernel

private def box27971_9_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_9_gram2_run0.bind (run row27971Orientation.signs 23 0x2163618263726172763232b176818271b2618261762121306320321032b671b4637232b1b7817681b26161802180))).map Grid.toRows)
private def box27971_9_gram2_run32 : Option (Grid 12) := box27971_9_gram2_run32Rows.map Grid.ofRows
private theorem box27971_9_gram2_run32_eq : (box27971_9_gram2_run0.bind (run row27971Orientation.signs 23 0x2163618263726172763232b176818271b2618261762121306320321032b671b4637232b1b7817681b26161802180)) = box27971_9_gram2_run32 := by decide +kernel

private theorem box27971_9_gram2_run : box27971_9_gram1_left.bind (run row27971Orientation.signs 55 0x2163618263726172763232b176818271b2618261762121306320321032b671b4637232b1b7817681b26161802180b210321073b871b482b3b45343b132b1b7816081b26180312180b210321061a871b482b38193b45343b14391b78161b021b0b210a19591b381b380b3b451b031) = box27971_9_gram2_run32 :=
  run_from_eq row27971Orientation.signs 32 23 0x2163618263726172763232b176818271b2618261762121306320321032b671b4637232b1b7817681b26161802180b210321073b871b482b3b45343b132b1b7816081b26180312180b210321061a871b482b38193b45343b14391b78161b021b0b210a19591b381b380b3b451b031 box27971_9_gram2_run0_eq (box27971_9_gram2_run32_eq)

def box27971_9_gram2 : Tree 12 := .close 55 0x2163618263726172763232b176818271b2618261762121306320321032b671b4637232b1b7817681b26161802180b210321073b871b482b3b45343b132b1b7816081b26180312180b210321061a871b482b38193b45343b14391b78161b021b0b210a19591b381b380b3b451b031
private theorem box27971_9_gram2_checked : box27971_9_gram2.checkToFrom row27971Orientation.signs (fun _ => false) box27971_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box27971_9_gram2_run (by decide +kernel)

private def box27971_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_9_gram1_right.bind (run row27971Orientation.signs 19 0x529775b1b781978132108193a093927121b0a39575b4b27495b391b353b152b1b781b451b031))).map Grid.toRows)
private def box27971_9_gram3_run0 : Option (Grid 12) := box27971_9_gram3_run0Rows.map Grid.ofRows
private theorem box27971_9_gram3_run0_eq : (box27971_9_gram1_right.bind (run row27971Orientation.signs 19 0x529775b1b781978132108193a093927121b0a39575b4b27495b391b353b152b1b781b451b031)) = box27971_9_gram3_run0 := by decide +kernel

private theorem box27971_9_gram3_run : box27971_9_gram1_right.bind (run row27971Orientation.signs 19 0x529775b1b781978132108193a093927121b0a39575b4b27495b391b353b152b1b781b451b031) = box27971_9_gram3_run0 :=
  box27971_9_gram3_run0_eq

private def box27971_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_9_gram3_run0 0 0 1 11 (77420554952947) false).map Grid.toRows)
private def box27971_9_gram3_left : Option (Grid 12) := box27971_9_gram3_leftRows.map Grid.ofRows
private theorem box27971_9_gram3_left_eq : splitChild? row27971Orientation.signs box27971_9_gram3_run0 0 0 1 11 (77420554952947) false = box27971_9_gram3_left := by decide +kernel

private def box27971_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_9_gram3_run0 0 0 1 11 (77420554952947) true).map Grid.toRows)
private def box27971_9_gram3_right : Option (Grid 12) := box27971_9_gram3_rightRows.map Grid.ofRows
private theorem box27971_9_gram3_right_eq : splitChild? row27971Orientation.signs box27971_9_gram3_run0 0 0 1 11 (77420554952947) true = box27971_9_gram3_right := by decide +kernel

private def box27971_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_9_gram3_left.bind (run row27971Orientation.signs 11 0xb16261b021b0b21061a8a194b27494b343b1b451b031))).map Grid.toRows)
private def box27971_9_gram4_run0 : Option (Grid 12) := box27971_9_gram4_run0Rows.map Grid.ofRows
private theorem box27971_9_gram4_run0_eq : (box27971_9_gram3_left.bind (run row27971Orientation.signs 11 0xb16261b021b0b21061a8a194b27494b343b1b451b031)) = box27971_9_gram4_run0 := by decide +kernel

private theorem box27971_9_gram4_run : box27971_9_gram3_left.bind (run row27971Orientation.signs 11 0xb16261b021b0b21061a8a194b27494b343b1b451b031) = box27971_9_gram4_run0 :=
  box27971_9_gram4_run0_eq

def box27971_9_gram4 : Tree 12 := .close 11 0xb16261b021b0b21061a8a194b27494b343b1b451b031
private theorem box27971_9_gram4_checked : box27971_9_gram4.checkToFrom row27971Orientation.signs (fun _ => false) box27971_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box27971_9_gram4_run (by decide +kernel)

private def box27971_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_9_gram3_right.bind (run row27971Orientation.signs 32 0xb0a4a043ba62a062b281a28160818271b261826161b021b0b210a8b961a860a8a0b6b2a6ba95a395a09580b4a19495b394b391b381b3a253ba4353b143b150b140b1b451b031))).map Grid.toRows)
private def box27971_9_gram5_run0 : Option (Grid 12) := box27971_9_gram5_run0Rows.map Grid.ofRows
private theorem box27971_9_gram5_run0_eq : (box27971_9_gram3_right.bind (run row27971Orientation.signs 32 0xb0a4a043ba62a062b281a28160818271b261826161b021b0b210a8b961a860a8a0b6b2a6ba95a395a09580b4a19495b394b391b381b3a253ba4353b143b150b140b1b451b031)) = box27971_9_gram5_run0 := by decide +kernel

private def box27971_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_9_gram5_run0.bind (run row27971Orientation.signs 3 0xb0a4a043ba62))).map Grid.toRows)
private def box27971_9_gram5_run32 : Option (Grid 12) := box27971_9_gram5_run32Rows.map Grid.ofRows
private theorem box27971_9_gram5_run32_eq : (box27971_9_gram5_run0.bind (run row27971Orientation.signs 3 0xb0a4a043ba62)) = box27971_9_gram5_run32 := by decide +kernel

private theorem box27971_9_gram5_run : box27971_9_gram3_right.bind (run row27971Orientation.signs 35 0xb0a4a043ba62a062b281a28160818271b261826161b021b0b210a8b961a860a8a0b6b2a6ba95a395a09580b4a19495b394b391b381b3a253ba4353b143b150b140b1b451b031) = box27971_9_gram5_run32 :=
  run_from_eq row27971Orientation.signs 32 3 0xb0a4a043ba62a062b281a28160818271b261826161b021b0b210a8b961a860a8a0b6b2a6ba95a395a09580b4a19495b394b391b381b3a253ba4353b143b150b140b1b451b031 box27971_9_gram5_run0_eq (box27971_9_gram5_run32_eq)

def box27971_9_gram5 : Tree 12 := .close 35 0xb0a4a043ba62a062b281a28160818271b261826161b021b0b210a8b961a860a8a0b6b2a6ba95a395a09580b4a19495b394b391b381b3a253ba4353b143b150b140b1b451b031
private theorem box27971_9_gram5_checked : box27971_9_gram5.checkToFrom row27971Orientation.signs (fun _ => false) box27971_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box27971_9_gram5_run (by decide +kernel)

def box27971_9_gram3 : Tree 12 := .split 19 0x529775b1b781978132108193a093927121b0a39575b4b27495b391b353b152b1b781b451b031 1 11 (77420554952947) box27971_9_gram4 box27971_9_gram5
private theorem box27971_9_gram3_checked : box27971_9_gram3.checkToFrom row27971Orientation.signs (fun _ => false) box27971_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27971_9_gram3_run box27971_9_gram3_left_eq box27971_9_gram3_right_eq box27971_9_gram4_checked box27971_9_gram5_checked

def box27971_9_gram1 : Tree 12 := .split 2 0x91b881b3 1 11 (60476423796784) box27971_9_gram2 box27971_9_gram3
private theorem box27971_9_gram1_checked : box27971_9_gram1.checkToFrom row27971Orientation.signs (fun _ => false) box27971_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27971_9_gram1_run box27971_9_gram1_left_eq box27971_9_gram1_right_eq box27971_9_gram2_checked box27971_9_gram3_checked

private def box27971_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_9_gram0_right.bind (run row27971Orientation.signs 32 0xb162b1526152b251213032b852972187b2a682a692a532a5a395a29586b4a574a76495b365b381b3ba636182a352763284b152b1a891a79192818271b4519541534161b094a0a190ba4021306320321097b894b873b843b864a85287b2a682a692a532a5a395a09586b463b471b460b4ba84a184a574b15495b385b391b381b3ba53a06284b143b152b140b1a891a7915091b781a2818271b451b74175415341b031903121b097b843b864a85287b2a682a6a39586b471b460b4ba84a784a184b15495b385b391b381b3ba5384b143b1b781a2818271b451b74175415341b03121b043b864a8b2a6a39571b4ba84a184b15495b381b3a25384b143b1b781b4515341b031321043b852975287a39571b4b154b78192718271b4517541534121b043b891b871b4b15495b385b381b343b1b781b4515341b03181b471b4b274b154b04384b143b1b451b15464b3b45143b875b4b154b781b451))).map Grid.toRows)
private def box27971_9_gram6_run0 : Option (Grid 12) := box27971_9_gram6_run0Rows.map Grid.ofRows
private theorem box27971_9_gram6_run0_eq : (box27971_9_gram0_right.bind (run row27971Orientation.signs 32 0xb162b1526152b251213032b852972187b2a682a692a532a5a395a29586b4a574a76495b365b381b3ba636182a352763284b152b1a891a79192818271b4519541534161b094a0a190ba4021306320321097b894b873b843b864a85287b2a682a692a532a5a395a09586b463b471b460b4ba84a184a574b15495b385b391b381b3ba53a06284b143b152b140b1a891a7915091b781a2818271b451b74175415341b031903121b097b843b864a85287b2a682a6a39586b471b460b4ba84a784a184b15495b385b391b381b3ba5384b143b1b781a2818271b451b74175415341b03121b043b864a8b2a6a39571b4ba84a184b15495b381b3a25384b143b1b781b4515341b031321043b852975287a39571b4b154b78192718271b4517541534121b043b891b871b4b15495b385b381b343b1b781b4515341b03181b471b4b274b154b04384b143b1b451b15464b3b45143b875b4b154b781b451)) = box27971_9_gram6_run0 := by decide +kernel

private def box27971_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_9_gram6_run0.bind (run row27971Orientation.signs 32 0xb162b1526152b251213032b852972187b2a682a692a532a5a395a29586b4a574a76495b365b381b3ba636182a352763284b152b1a891a79192818271b4519541534161b094a0a190ba4021306320321097b894b873b843b864a85287b2a682a692a532a5a395a09586b463b471b460b4ba84a184a574b15495b385b391b381b3ba53a06284b143b152b140b1a891a7915091b781a2818271b451b74175415341b031903121b097b843b864a85287b2a682a6a39586b471b460b4ba84a784a184b15495b385b391b381b3ba5384b143b1b781a2818271b451b74175415341b03121b043b864a8b2a6a39571b4ba84a184b15495b381b3a25384b143b1b781b4515341b031321043b852975287a39571b4b154b78192718271))).map Grid.toRows)
private def box27971_9_gram6_run32 : Option (Grid 12) := box27971_9_gram6_run32Rows.map Grid.ofRows
private theorem box27971_9_gram6_run32_eq : (box27971_9_gram6_run0.bind (run row27971Orientation.signs 32 0xb162b1526152b251213032b852972187b2a682a692a532a5a395a29586b4a574a76495b365b381b3ba636182a352763284b152b1a891a79192818271b4519541534161b094a0a190ba4021306320321097b894b873b843b864a85287b2a682a692a532a5a395a09586b463b471b460b4ba84a184a574b15495b385b391b381b3ba53a06284b143b152b140b1a891a7915091b781a2818271b451b74175415341b031903121b097b843b864a85287b2a682a6a39586b471b460b4ba84a784a184b15495b385b391b381b3ba5384b143b1b781a2818271b451b74175415341b03121b043b864a8b2a6a39571b4ba84a184b15495b381b3a25384b143b1b781b4515341b031321043b852975287a39571b4b154b78192718271)) = box27971_9_gram6_run32 := by decide +kernel

private def box27971_9_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_9_gram6_run32.bind (run row27971Orientation.signs 32 0xb162b1526152b251213032b852972187b2a682a692a532a5a395a29586b4a574a76495b365b381b3ba636182a352763284b152b1a891a79192818271b4519541534161b094a0a190ba4021306320321097b894b873b843b864a85287b2a682a692a532a5a395a09586b463b471b460b4ba84a184a574b15495b385b391b381b3ba53a06284b143b152b140b1a891a7915091b781a2818271b451b74175415341b031903121b097b843b864a85287b2a682a6a39586b471b460b4ba84a784a184b15495b385b391b381b3ba5384b143b1b781a2818271b451))).map Grid.toRows)
private def box27971_9_gram6_run64 : Option (Grid 12) := box27971_9_gram6_run64Rows.map Grid.ofRows
private theorem box27971_9_gram6_run64_eq : (box27971_9_gram6_run32.bind (run row27971Orientation.signs 32 0xb162b1526152b251213032b852972187b2a682a692a532a5a395a29586b4a574a76495b365b381b3ba636182a352763284b152b1a891a79192818271b4519541534161b094a0a190ba4021306320321097b894b873b843b864a85287b2a682a692a532a5a395a09586b463b471b460b4ba84a184a574b15495b385b391b381b3ba53a06284b143b152b140b1a891a7915091b781a2818271b451b74175415341b031903121b097b843b864a85287b2a682a6a39586b471b460b4ba84a784a184b15495b385b391b381b3ba5384b143b1b781a2818271b451)) = box27971_9_gram6_run64 := by decide +kernel

private def box27971_9_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_9_gram6_run64.bind (run row27971Orientation.signs 32 0xb162b1526152b251213032b852972187b2a682a692a532a5a395a29586b4a574a76495b365b381b3ba636182a352763284b152b1a891a79192818271b4519541534161b094a0a190ba4021306320321097b894b873b843b864a85287b2a682a692a532a5a395a09586b463b471b460b4ba84a184a574b15495b385b391b381b3ba53a06284b143b152b140b1a891a7915091b781a2818271))).map Grid.toRows)
private def box27971_9_gram6_run96 : Option (Grid 12) := box27971_9_gram6_run96Rows.map Grid.ofRows
private theorem box27971_9_gram6_run96_eq : (box27971_9_gram6_run64.bind (run row27971Orientation.signs 32 0xb162b1526152b251213032b852972187b2a682a692a532a5a395a29586b4a574a76495b365b381b3ba636182a352763284b152b1a891a79192818271b4519541534161b094a0a190ba4021306320321097b894b873b843b864a85287b2a682a692a532a5a395a09586b463b471b460b4ba84a184a574b15495b385b391b381b3ba53a06284b143b152b140b1a891a7915091b781a2818271)) = box27971_9_gram6_run96 := by decide +kernel

private def box27971_9_gram6_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_9_gram6_run96.bind (run row27971Orientation.signs 32 0xb162b1526152b251213032b852972187b2a682a692a532a5a395a29586b4a574a76495b365b381b3ba636182a352763284b152b1a891a79192818271b4519541534161b094a0a190ba4021306320321097b894b873b843b8))).map Grid.toRows)
private def box27971_9_gram6_run128 : Option (Grid 12) := box27971_9_gram6_run128Rows.map Grid.ofRows
private theorem box27971_9_gram6_run128_eq : (box27971_9_gram6_run96.bind (run row27971Orientation.signs 32 0xb162b1526152b251213032b852972187b2a682a692a532a5a395a29586b4a574a76495b365b381b3ba636182a352763284b152b1a891a79192818271b4519541534161b094a0a190ba4021306320321097b894b873b843b8)) = box27971_9_gram6_run128 := by decide +kernel

private def box27971_9_gram6_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_9_gram6_run128.bind (run row27971Orientation.signs 12 0xb162b1526152b251213032b852972187b2a682a692a532a5))).map Grid.toRows)
private def box27971_9_gram6_run160 : Option (Grid 12) := box27971_9_gram6_run160Rows.map Grid.ofRows
private theorem box27971_9_gram6_run160_eq : (box27971_9_gram6_run128.bind (run row27971Orientation.signs 12 0xb162b1526152b251213032b852972187b2a682a692a532a5)) = box27971_9_gram6_run160 := by decide +kernel

private theorem box27971_9_gram6_run : box27971_9_gram0_right.bind (run row27971Orientation.signs 172 0xb162b1526152b251213032b852972187b2a682a692a532a5a395a29586b4a574a76495b365b381b3ba636182a352763284b152b1a891a79192818271b4519541534161b094a0a190ba4021306320321097b894b873b843b864a85287b2a682a692a532a5a395a09586b463b471b460b4ba84a184a574b15495b385b391b381b3ba53a06284b143b152b140b1a891a7915091b781a2818271b451b74175415341b031903121b097b843b864a85287b2a682a6a39586b471b460b4ba84a784a184b15495b385b391b381b3ba5384b143b1b781a2818271b451b74175415341b03121b043b864a8b2a6a39571b4ba84a184b15495b381b3a25384b143b1b781b4515341b031321043b852975287a39571b4b154b78192718271b4517541534121b043b891b871b4b15495b385b381b343b1b781b4515341b03181b471b4b274b154b04384b143b1b451b15464b3b45143b875b4b154b781b451) = box27971_9_gram6_run160 :=
  run_from_eq row27971Orientation.signs 32 140 0xb162b1526152b251213032b852972187b2a682a692a532a5a395a29586b4a574a76495b365b381b3ba636182a352763284b152b1a891a79192818271b4519541534161b094a0a190ba4021306320321097b894b873b843b864a85287b2a682a692a532a5a395a09586b463b471b460b4ba84a184a574b15495b385b391b381b3ba53a06284b143b152b140b1a891a7915091b781a2818271b451b74175415341b031903121b097b843b864a85287b2a682a6a39586b471b460b4ba84a784a184b15495b385b391b381b3ba5384b143b1b781a2818271b451b74175415341b03121b043b864a8b2a6a39571b4ba84a184b15495b381b3a25384b143b1b781b4515341b031321043b852975287a39571b4b154b78192718271b4517541534121b043b891b871b4b15495b385b381b343b1b781b4515341b03181b471b4b274b154b04384b143b1b451b15464b3b45143b875b4b154b781b451 box27971_9_gram6_run0_eq (run_from_eq row27971Orientation.signs 32 108 0xb162b1526152b251213032b852972187b2a682a692a532a5a395a29586b4a574a76495b365b381b3ba636182a352763284b152b1a891a79192818271b4519541534161b094a0a190ba4021306320321097b894b873b843b864a85287b2a682a692a532a5a395a09586b463b471b460b4ba84a184a574b15495b385b391b381b3ba53a06284b143b152b140b1a891a7915091b781a2818271b451b74175415341b031903121b097b843b864a85287b2a682a6a39586b471b460b4ba84a784a184b15495b385b391b381b3ba5384b143b1b781a2818271b451b74175415341b03121b043b864a8b2a6a39571b4ba84a184b15495b381b3a25384b143b1b781b4515341b031321043b852975287a39571b4b154b78192718271 box27971_9_gram6_run32_eq (run_from_eq row27971Orientation.signs 32 76 0xb162b1526152b251213032b852972187b2a682a692a532a5a395a29586b4a574a76495b365b381b3ba636182a352763284b152b1a891a79192818271b4519541534161b094a0a190ba4021306320321097b894b873b843b864a85287b2a682a692a532a5a395a09586b463b471b460b4ba84a184a574b15495b385b391b381b3ba53a06284b143b152b140b1a891a7915091b781a2818271b451b74175415341b031903121b097b843b864a85287b2a682a6a39586b471b460b4ba84a784a184b15495b385b391b381b3ba5384b143b1b781a2818271b451 box27971_9_gram6_run64_eq (run_from_eq row27971Orientation.signs 32 44 0xb162b1526152b251213032b852972187b2a682a692a532a5a395a29586b4a574a76495b365b381b3ba636182a352763284b152b1a891a79192818271b4519541534161b094a0a190ba4021306320321097b894b873b843b864a85287b2a682a692a532a5a395a09586b463b471b460b4ba84a184a574b15495b385b391b381b3ba53a06284b143b152b140b1a891a7915091b781a2818271 box27971_9_gram6_run96_eq (run_from_eq row27971Orientation.signs 32 12 0xb162b1526152b251213032b852972187b2a682a692a532a5a395a29586b4a574a76495b365b381b3ba636182a352763284b152b1a891a79192818271b4519541534161b094a0a190ba4021306320321097b894b873b843b8 box27971_9_gram6_run128_eq (box27971_9_gram6_run160_eq)))))

def box27971_9_gram6 : Tree 12 := .close 172 0xb162b1526152b251213032b852972187b2a682a692a532a5a395a29586b4a574a76495b365b381b3ba636182a352763284b152b1a891a79192818271b4519541534161b094a0a190ba4021306320321097b894b873b843b864a85287b2a682a692a532a5a395a09586b463b471b460b4ba84a184a574b15495b385b391b381b3ba53a06284b143b152b140b1a891a7915091b781a2818271b451b74175415341b031903121b097b843b864a85287b2a682a6a39586b471b460b4ba84a784a184b15495b385b391b381b3ba5384b143b1b781a2818271b451b74175415341b03121b043b864a8b2a6a39571b4ba84a184b15495b381b3a25384b143b1b781b4515341b031321043b852975287a39571b4b154b78192718271b4517541534121b043b891b871b4b15495b385b381b343b1b781b4515341b03181b471b4b274b154b04384b143b1b451b15464b3b45143b875b4b154b781b451
private theorem box27971_9_gram6_checked : box27971_9_gram6.checkToFrom row27971Orientation.signs (fun _ => false) box27971_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box27971_9_gram6_run (by decide +kernel)

def box27971_9_gram0 : Tree 12 := .split 13 0x21303210213032102130321063b861b8b198b2868593b0938271 1 11 (94364686109110) box27971_9_gram1 box27971_9_gram6
private theorem box27971_9_gram0_checked : box27971_9_gram0.checkToFrom row27971Orientation.signs (fun _ => false) box27971_9_start = true :=
  Tree.checkToFrom_split_eq box27971_9_gram0_run box27971_9_gram0_left_eq box27971_9_gram0_right_eq box27971_9_gram1_checked box27971_9_gram6_checked

def box27971_9 : CoherenceTree 12 := .box box27971_9_gram0

theorem box27971_9_checked : box27971_9.withAngles row27971Pattern row27971Orientation.signs row27971Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27971Pattern) (s := row27971Orientation.signs) (cuts := row27971Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27971_9_gram0)
    box27971_9_start_eq box27971_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
