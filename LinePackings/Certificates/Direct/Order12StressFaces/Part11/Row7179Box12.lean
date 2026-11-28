module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 7179 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box7179_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row7179Pattern row7179Cuts (208221114021707, 208959985835573)))).map Grid.toRows)
private def box7179_12_start : Option (Grid 12) := box7179_12_startRows.map Grid.ofRows
private theorem box7179_12_start_eq : (some (angleStart row7179Pattern row7179Cuts (208221114021707, 208959985835573))) = box7179_12_start := by decide +kernel

private def box7179_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_12_start.bind (run row7179Orientation.signs 32 0x87b58265b165b586b1959165718386735163706365b853a8b5869586518687b596b57685a875b86586737621217096b895b865b8b586958687b596b5b865718386737063b0627621217065b8b5869586b28687b596b586b5b86551a4a183))).map Grid.toRows)
private def box7179_12_gram0_run0 : Option (Grid 12) := box7179_12_gram0_run0Rows.map Grid.ofRows
private theorem box7179_12_gram0_run0_eq : (box7179_12_start.bind (run row7179Orientation.signs 32 0x87b58265b165b586b1959165718386735163706365b853a8b5869586518687b596b57685a875b86586737621217096b895b865b8b586958687b596b5b865718386737063b0627621217065b8b5869586b28687b596b586b5b86551a4a183)) = box7179_12_gram0_run0 := by decide +kernel

private def box7179_12_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_12_gram0_run0.bind (run row7179Orientation.signs 15 0x87b58265b165b586b1959165718386735163706365b853a8b58695865186))).map Grid.toRows)
private def box7179_12_gram0_run32 : Option (Grid 12) := box7179_12_gram0_run32Rows.map Grid.ofRows
private theorem box7179_12_gram0_run32_eq : (box7179_12_gram0_run0.bind (run row7179Orientation.signs 15 0x87b58265b165b586b1959165718386735163706365b853a8b58695865186)) = box7179_12_gram0_run32 := by decide +kernel

private theorem box7179_12_gram0_run : box7179_12_start.bind (run row7179Orientation.signs 47 0x87b58265b165b586b1959165718386735163706365b853a8b5869586518687b596b57685a875b86586737621217096b895b865b8b586958687b596b5b865718386737063b0627621217065b8b5869586b28687b596b586b5b86551a4a183) = box7179_12_gram0_run32 :=
  run_from_eq row7179Orientation.signs 32 15 0x87b58265b165b586b1959165718386735163706365b853a8b5869586518687b596b57685a875b86586737621217096b895b865b8b586958687b596b5b865718386737063b0627621217065b8b5869586b28687b596b586b5b86551a4a183 box7179_12_gram0_run0_eq (box7179_12_gram0_run32_eq)

private def box7179_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_12_gram0_run32 0 0 3 5 (-112602842867064) false).map Grid.toRows)
private def box7179_12_gram0_left : Option (Grid 12) := box7179_12_gram0_leftRows.map Grid.ofRows
private theorem box7179_12_gram0_left_eq : splitChild? row7179Orientation.signs box7179_12_gram0_run32 0 0 3 5 (-112602842867064) false = box7179_12_gram0_left := by decide +kernel

private def box7179_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_12_gram0_run32 0 0 3 5 (-112602842867064) true).map Grid.toRows)
private def box7179_12_gram0_right : Option (Grid 12) := box7179_12_gram0_rightRows.map Grid.ofRows
private theorem box7179_12_gram0_right_eq : splitChild? row7179Orientation.signs box7179_12_gram0_run32 0 0 3 5 (-112602842867064) true = box7179_12_gram0_right := by decide +kernel

private def box7179_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_12_gram0_left.bind (run row7179Orientation.signs 13 0x5381536151866185817571835183867351636153536176212170))).map Grid.toRows)
private def box7179_12_gram1_run0 : Option (Grid 12) := box7179_12_gram1_run0Rows.map Grid.ofRows
private theorem box7179_12_gram1_run0_eq : (box7179_12_gram0_left.bind (run row7179Orientation.signs 13 0x5381536151866185817571835183867351636153536176212170)) = box7179_12_gram1_run0 := by decide +kernel

private theorem box7179_12_gram1_run : box7179_12_gram0_left.bind (run row7179Orientation.signs 13 0x5381536151866185817571835183867351636153536176212170) = box7179_12_gram1_run0 :=
  box7179_12_gram1_run0_eq

def box7179_12_gram1 : Tree 12 := .close 13 0x5381536151866185817571835183867351636153536176212170
private theorem box7179_12_gram1_checked : box7179_12_gram1.checkToFrom row7179Orientation.signs (fun _ => false) box7179_12_gram0_left = true :=
  Tree.checkToFrom_close_eq box7179_12_gram1_run (by decide +kernel)

private def box7179_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_12_gram0_right.bind (run row7179Orientation.signs 32 0x40318270321087b542a5a285a875a375718370638753437176212170b58687b57183867370637621217053a8b58687b5a87571838673706376212170b58687b58673706376212170b586867370638753762121707183706376212170))).map Grid.toRows)
private def box7179_12_gram2_run0 : Option (Grid 12) := box7179_12_gram2_run0Rows.map Grid.ofRows
private theorem box7179_12_gram2_run0_eq : (box7179_12_gram0_right.bind (run row7179Orientation.signs 32 0x40318270321087b542a5a285a875a375718370638753437176212170b58687b57183867370637621217053a8b58687b5a87571838673706376212170b58687b58673706376212170b586867370638753762121707183706376212170)) = box7179_12_gram2_run0 := by decide +kernel

private def box7179_12_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_12_gram2_run0.bind (run row7179Orientation.signs 14 0x40318270321087b542a5a285a875a375718370638753437176212170))).map Grid.toRows)
private def box7179_12_gram2_run32 : Option (Grid 12) := box7179_12_gram2_run32Rows.map Grid.ofRows
private theorem box7179_12_gram2_run32_eq : (box7179_12_gram2_run0.bind (run row7179Orientation.signs 14 0x40318270321087b542a5a285a875a375718370638753437176212170)) = box7179_12_gram2_run32 := by decide +kernel

private theorem box7179_12_gram2_run : box7179_12_gram0_right.bind (run row7179Orientation.signs 46 0x40318270321087b542a5a285a875a375718370638753437176212170b58687b57183867370637621217053a8b58687b5a87571838673706376212170b58687b58673706376212170b586867370638753762121707183706376212170) = box7179_12_gram2_run32 :=
  run_from_eq row7179Orientation.signs 32 14 0x40318270321087b542a5a285a875a375718370638753437176212170b58687b57183867370637621217053a8b58687b5a87571838673706376212170b58687b58673706376212170b586867370638753762121707183706376212170 box7179_12_gram2_run0_eq (box7179_12_gram2_run32_eq)

private def box7179_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_12_gram2_run32 0 0 2 3 (85932781281146) false).map Grid.toRows)
private def box7179_12_gram2_left : Option (Grid 12) := box7179_12_gram2_leftRows.map Grid.ofRows
private theorem box7179_12_gram2_left_eq : splitChild? row7179Orientation.signs box7179_12_gram2_run32 0 0 2 3 (85932781281146) false = box7179_12_gram2_left := by decide +kernel

private def box7179_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_12_gram2_run32 0 0 2 3 (85932781281146) true).map Grid.toRows)
private def box7179_12_gram2_right : Option (Grid 12) := box7179_12_gram2_rightRows.map Grid.ofRows
private theorem box7179_12_gram2_right_eq : splitChild? row7179Orientation.signs box7179_12_gram2_run32 0 0 2 3 (85932781281146) true = box7179_12_gram2_right := by decide +kernel

private def box7179_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_12_gram2_left.bind (run row7179Orientation.signs 32 0xa3848461432184b0b4804230b08664b540b5846584a354a3b083867381635062403176214321b4806430421064b95486508642a5a285a875b375846584a371838673326140314321b48064306130421087b6b586b086867360323261643140317621432142102163))).map Grid.toRows)
private def box7179_12_gram3_run0 : Option (Grid 12) := box7179_12_gram3_run0Rows.map Grid.ofRows
private theorem box7179_12_gram3_run0_eq : (box7179_12_gram2_left.bind (run row7179Orientation.signs 32 0xa3848461432184b0b4804230b08664b540b5846584a354a3b083867381635062403176214321b4806430421064b95486508642a5a285a875b375846584a371838673326140314321b48064306130421087b6b586b086867360323261643140317621432142102163)) = box7179_12_gram3_run0 := by decide +kernel

private def box7179_12_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_12_gram3_run0.bind (run row7179Orientation.signs 20 0xa3848461432184b0b4804230b08664b540b5846584a354a3b083867381635062403176214321b480))).map Grid.toRows)
private def box7179_12_gram3_run32 : Option (Grid 12) := box7179_12_gram3_run32Rows.map Grid.ofRows
private theorem box7179_12_gram3_run32_eq : (box7179_12_gram3_run0.bind (run row7179Orientation.signs 20 0xa3848461432184b0b4804230b08664b540b5846584a354a3b083867381635062403176214321b480)) = box7179_12_gram3_run32 := by decide +kernel

private theorem box7179_12_gram3_run : box7179_12_gram2_left.bind (run row7179Orientation.signs 52 0xa3848461432184b0b4804230b08664b540b5846584a354a3b083867381635062403176214321b4806430421064b95486508642a5a285a875b375846584a371838673326140314321b48064306130421087b6b586b086867360323261643140317621432142102163) = box7179_12_gram3_run32 :=
  run_from_eq row7179Orientation.signs 32 20 0xa3848461432184b0b4804230b08664b540b5846584a354a3b083867381635062403176214321b4806430421064b95486508642a5a285a875b375846584a371838673326140314321b48064306130421087b6b586b086867360323261643140317621432142102163 box7179_12_gram3_run0_eq (box7179_12_gram3_run32_eq)

def box7179_12_gram3 : Tree 12 := .close 52 0xa3848461432184b0b4804230b08664b540b5846584a354a3b083867381635062403176214321b4806430421064b95486508642a5a285a875b375846584a371838673326140314321b48064306130421087b6b586b086867360323261643140317621432142102163
private theorem box7179_12_gram3_checked : box7179_12_gram3.checkToFrom row7179Orientation.signs (fun _ => false) box7179_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box7179_12_gram3_run (by decide +kernel)

private def box7179_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_12_gram2_right.bind (run row7179Orientation.signs 32 0xb830b32080b6b08680b360b3b083b8738673b263b063b372b3626032b271b24187317621b421b270b170b450423021304210321050b754a787b6b186b08642a5a285a8757183b0838673817361737063b3727132603240517231403176217421432121304210321051b787b6b586b286b1865186508660838673817371323271723176212130))).map Grid.toRows)
private def box7179_12_gram4_run0 : Option (Grid 12) := box7179_12_gram4_run0Rows.map Grid.ofRows
private theorem box7179_12_gram4_run0_eq : (box7179_12_gram2_right.bind (run row7179Orientation.signs 32 0xb830b32080b6b08680b360b3b083b8738673b263b063b372b3626032b271b24187317621b421b270b170b450423021304210321050b754a787b6b186b08642a5a285a8757183b0838673817361737063b3727132603240517231403176217421432121304210321051b787b6b586b286b1865186508660838673817371323271723176212130)) = box7179_12_gram4_run0 := by decide +kernel

private def box7179_12_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_12_gram4_run0.bind (run row7179Orientation.signs 32 0xb830b32080b6b08680b360b3b083b8738673b263b063b372b3626032b271b24187317621b421b270b170b450423021304210321050b754a787b6b186b08642a5a285a8757183))).map Grid.toRows)
private def box7179_12_gram4_run32 : Option (Grid 12) := box7179_12_gram4_run32Rows.map Grid.ofRows
private theorem box7179_12_gram4_run32_eq : (box7179_12_gram4_run0.bind (run row7179Orientation.signs 32 0xb830b32080b6b08680b360b3b083b8738673b263b063b372b3626032b271b24187317621b421b270b170b450423021304210321050b754a787b6b186b08642a5a285a8757183)) = box7179_12_gram4_run32 := by decide +kernel

private def box7179_12_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_12_gram4_run32.bind (run row7179Orientation.signs 3 0xb830b32080b6))).map Grid.toRows)
private def box7179_12_gram4_run64 : Option (Grid 12) := box7179_12_gram4_run64Rows.map Grid.ofRows
private theorem box7179_12_gram4_run64_eq : (box7179_12_gram4_run32.bind (run row7179Orientation.signs 3 0xb830b32080b6)) = box7179_12_gram4_run64 := by decide +kernel

private theorem box7179_12_gram4_run : box7179_12_gram2_right.bind (run row7179Orientation.signs 67 0xb830b32080b6b08680b360b3b083b8738673b263b063b372b3626032b271b24187317621b421b270b170b450423021304210321050b754a787b6b186b08642a5a285a8757183b0838673817361737063b3727132603240517231403176217421432121304210321051b787b6b586b286b1865186508660838673817371323271723176212130) = box7179_12_gram4_run64 :=
  run_from_eq row7179Orientation.signs 32 35 0xb830b32080b6b08680b360b3b083b8738673b263b063b372b3626032b271b24187317621b421b270b170b450423021304210321050b754a787b6b186b08642a5a285a8757183b0838673817361737063b3727132603240517231403176217421432121304210321051b787b6b586b286b1865186508660838673817371323271723176212130 box7179_12_gram4_run0_eq (run_from_eq row7179Orientation.signs 32 3 0xb830b32080b6b08680b360b3b083b8738673b263b063b372b3626032b271b24187317621b421b270b170b450423021304210321050b754a787b6b186b08642a5a285a8757183 box7179_12_gram4_run32_eq (box7179_12_gram4_run64_eq))

def box7179_12_gram4 : Tree 12 := .close 67 0xb830b32080b6b08680b360b3b083b8738673b263b063b372b3626032b271b24187317621b421b270b170b450423021304210321050b754a787b6b186b08642a5a285a8757183b0838673817361737063b3727132603240517231403176217421432121304210321051b787b6b586b286b1865186508660838673817371323271723176212130
private theorem box7179_12_gram4_checked : box7179_12_gram4.checkToFrom row7179Orientation.signs (fun _ => false) box7179_12_gram2_right = true :=
  Tree.checkToFrom_close_eq box7179_12_gram4_run (by decide +kernel)

def box7179_12_gram2 : Tree 12 := .split 46 0x40318270321087b542a5a285a875a375718370638753437176212170b58687b57183867370637621217053a8b58687b5a87571838673706376212170b58687b58673706376212170b586867370638753762121707183706376212170 2 3 (85932781281146) box7179_12_gram3 box7179_12_gram4
private theorem box7179_12_gram2_checked : box7179_12_gram2.checkToFrom row7179Orientation.signs (fun _ => false) box7179_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box7179_12_gram2_run box7179_12_gram2_left_eq box7179_12_gram2_right_eq box7179_12_gram3_checked box7179_12_gram4_checked

def box7179_12_gram0 : Tree 12 := .split 47 0x87b58265b165b586b1959165718386735163706365b853a8b5869586518687b596b57685a875b86586737621217096b895b865b8b586958687b596b5b865718386737063b0627621217065b8b5869586b28687b596b586b5b86551a4a183 3 5 (-112602842867064) box7179_12_gram1 box7179_12_gram2
private theorem box7179_12_gram0_checked : box7179_12_gram0.checkToFrom row7179Orientation.signs (fun _ => false) box7179_12_start = true :=
  Tree.checkToFrom_split_eq box7179_12_gram0_run box7179_12_gram0_left_eq box7179_12_gram0_right_eq box7179_12_gram1_checked box7179_12_gram2_checked

def box7179_12 : CoherenceTree 12 := .box box7179_12_gram0

theorem box7179_12_checked : box7179_12.withAngles row7179Pattern row7179Orientation.signs row7179Cuts
    (fun _ _ => false) (208221114021707, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row7179Pattern) (s := row7179Orientation.signs) (cuts := row7179Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208959985835573)) (t := box7179_12_gram0)
    box7179_12_start_eq box7179_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
