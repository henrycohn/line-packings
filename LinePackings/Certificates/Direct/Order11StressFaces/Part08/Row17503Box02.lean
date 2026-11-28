module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram3
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram25
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram76
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram109
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram147
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram163
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram189
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram214
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram233
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram283
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram327
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram348
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram386
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram415
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram428
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram451
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram490
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram509
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram534
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram558
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram569
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram600
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram615
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram625
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram659
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram689
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram721
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram746
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram772
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram785
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram825
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram858
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram902
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram933
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram943
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram980
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram1005
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.box17503_2_gram1024

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box17503_2_gram75 : Tree 11 := .split 11 0xa28582a5a28582a5a28582a5a28582a5a28584a582a5 1 8 (145555394350447) box17503_2_gram76 box17503_2_gram109
private theorem box17503_2_gram75_checked : box17503_2_gram75.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram74_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram75_run box17503_2_gram75_left_eq box17503_2_gram75_right_eq box17503_2_gram76_checked box17503_2_gram109_checked

def box17503_2_gram188 : Tree 11 := .split 1 0x51a4 8 10 (-118038431887948) box17503_2_gram189 box17503_2_gram214
private theorem box17503_2_gram188_checked : box17503_2_gram188.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram162_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram188_run box17503_2_gram188_left_eq box17503_2_gram188_right_eq box17503_2_gram189_checked box17503_2_gram214_checked

def box17503_2_gram162 : Tree 11 := .split 1 0x8431 1 10 (66392500394353) box17503_2_gram163 box17503_2_gram188
private theorem box17503_2_gram162_checked : box17503_2_gram162.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram146_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram162_run box17503_2_gram162_left_eq box17503_2_gram162_right_eq box17503_2_gram163_checked box17503_2_gram188_checked

def box17503_2_gram146 : Tree 11 := .split 0 0x0 1 8 (145555394350447) box17503_2_gram147 box17503_2_gram162
private theorem box17503_2_gram146_checked : box17503_2_gram146.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram74_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram146_run box17503_2_gram146_left_eq box17503_2_gram146_right_eq box17503_2_gram147_checked box17503_2_gram162_checked

def box17503_2_gram74 : Tree 11 := .split 0 0x0 8 10 (-143861397634744) box17503_2_gram75 box17503_2_gram146
private theorem box17503_2_gram74_checked : box17503_2_gram74.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram24_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram74_run box17503_2_gram74_left_eq box17503_2_gram74_right_eq box17503_2_gram75_checked box17503_2_gram146_checked

def box17503_2_gram24 : Tree 11 := .split 0 0x0 1 10 (40569534647557) box17503_2_gram25 box17503_2_gram74
private theorem box17503_2_gram24_checked : box17503_2_gram24.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram24_run box17503_2_gram24_left_eq box17503_2_gram24_right_eq box17503_2_gram25_checked box17503_2_gram74_checked

def box17503_2_gram2 : Tree 11 := .split 1 0xa285 1 8 (95603459572557) box17503_2_gram3 box17503_2_gram24
private theorem box17503_2_gram2_checked : box17503_2_gram2.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram2_run box17503_2_gram2_left_eq box17503_2_gram2_right_eq box17503_2_gram3_checked box17503_2_gram24_checked

def box17503_2_gram1 : Tree 11 := .split 0 0x0 8 10 (-92215466141151) box17503_2_gram2 box17503_2_gram233
private theorem box17503_2_gram1_checked : box17503_2_gram1.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram1_run box17503_2_gram1_left_eq box17503_2_gram1_right_eq box17503_2_gram2_checked box17503_2_gram233_checked

def box17503_2_gram326 : Tree 11 := .split 1 0xa041 8 10 (-143861397634744) box17503_2_gram327 box17503_2_gram348
private theorem box17503_2_gram326_checked : box17503_2_gram326.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram282_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram326_run box17503_2_gram326_left_eq box17503_2_gram326_right_eq box17503_2_gram327_checked box17503_2_gram348_checked

def box17503_2_gram282 : Tree 11 := .split 0 0x0 1 10 (143861397634743) box17503_2_gram283 box17503_2_gram326
private theorem box17503_2_gram282_checked : box17503_2_gram282.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram281_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram282_run box17503_2_gram282_left_eq box17503_2_gram282_right_eq box17503_2_gram283_checked box17503_2_gram326_checked

def box17503_2_gram385 : Tree 11 := .split 10 0xa28582a5a28582a5a28582a5a28582a5a28582a5 1 8 (145555394350447) box17503_2_gram386 box17503_2_gram415
private theorem box17503_2_gram385_checked : box17503_2_gram385.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram384_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram385_run box17503_2_gram385_left_eq box17503_2_gram385_right_eq box17503_2_gram386_checked box17503_2_gram415_checked

def box17503_2_gram427 : Tree 11 := .split 0 0x0 1 10 (118038431887946) box17503_2_gram428 box17503_2_gram451
private theorem box17503_2_gram427_checked : box17503_2_gram427.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram426_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram427_run box17503_2_gram427_left_eq box17503_2_gram427_right_eq box17503_2_gram428_checked box17503_2_gram451_checked

def box17503_2_gram489 : Tree 11 := .split 0 0x0 8 10 (-118038431887948) box17503_2_gram490 box17503_2_gram509
private theorem box17503_2_gram489_checked : box17503_2_gram489.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram488_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram489_run box17503_2_gram489_left_eq box17503_2_gram489_right_eq box17503_2_gram490_checked box17503_2_gram509_checked

def box17503_2_gram488 : Tree 11 := .split 1 0x8431 1 10 (118038431887946) box17503_2_gram489 box17503_2_gram534
private theorem box17503_2_gram488_checked : box17503_2_gram488.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram426_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram488_run box17503_2_gram488_left_eq box17503_2_gram488_right_eq box17503_2_gram489_checked box17503_2_gram534_checked

def box17503_2_gram426 : Tree 11 := .split 0 0x0 1 8 (145555394350447) box17503_2_gram427 box17503_2_gram488
private theorem box17503_2_gram426_checked : box17503_2_gram426.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram384_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram426_run box17503_2_gram426_left_eq box17503_2_gram426_right_eq box17503_2_gram427_checked box17503_2_gram488_checked

def box17503_2_gram384 : Tree 11 := .split 0 0x0 8 10 (-143861397634744) box17503_2_gram385 box17503_2_gram426
private theorem box17503_2_gram384_checked : box17503_2_gram384.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram383_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram384_run box17503_2_gram384_left_eq box17503_2_gram384_right_eq box17503_2_gram385_checked box17503_2_gram426_checked

def box17503_2_gram568 : Tree 11 := .split 0 0x0 1 10 (169684363381540) box17503_2_gram569 box17503_2_gram600
private theorem box17503_2_gram568_checked : box17503_2_gram568.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram567_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram568_run box17503_2_gram568_left_eq box17503_2_gram568_right_eq box17503_2_gram569_checked box17503_2_gram600_checked

def box17503_2_gram567 : Tree 11 := .split 0 0x0 1 8 (145555394350447) box17503_2_gram568 box17503_2_gram615
private theorem box17503_2_gram567_checked : box17503_2_gram567.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram557_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram567_run box17503_2_gram567_left_eq box17503_2_gram567_right_eq box17503_2_gram568_checked box17503_2_gram615_checked

def box17503_2_gram557 : Tree 11 := .split 1 0xa041 8 10 (-143861397634744) box17503_2_gram558 box17503_2_gram567
private theorem box17503_2_gram557_checked : box17503_2_gram557.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram383_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram557_run box17503_2_gram557_left_eq box17503_2_gram557_right_eq box17503_2_gram558_checked box17503_2_gram567_checked

def box17503_2_gram383 : Tree 11 := .split 0 0x0 1 10 (143861397634743) box17503_2_gram384 box17503_2_gram557
private theorem box17503_2_gram383_checked : box17503_2_gram383.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram281_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram383_run box17503_2_gram383_left_eq box17503_2_gram383_right_eq box17503_2_gram384_checked box17503_2_gram557_checked

def box17503_2_gram281 : Tree 11 := .split 2 0x82a5a285 1 8 (95603459572557) box17503_2_gram282 box17503_2_gram383
private theorem box17503_2_gram281_checked : box17503_2_gram281.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram280_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram281_run box17503_2_gram281_left_eq box17503_2_gram281_right_eq box17503_2_gram282_checked box17503_2_gram383_checked

def box17503_2_gram720 : Tree 11 := .split 3 0x91a451a4a041 8 10 (-66392500394355) box17503_2_gram721 box17503_2_gram746
private theorem box17503_2_gram720_checked : box17503_2_gram720.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram688_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram720_run box17503_2_gram720_left_eq box17503_2_gram720_right_eq box17503_2_gram721_checked box17503_2_gram746_checked

def box17503_2_gram688 : Tree 11 := .split 1 0x8431 1 10 (118038431887946) box17503_2_gram689 box17503_2_gram720
private theorem box17503_2_gram688_checked : box17503_2_gram688.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram658_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram688_run box17503_2_gram688_left_eq box17503_2_gram688_right_eq box17503_2_gram689_checked box17503_2_gram720_checked

def box17503_2_gram658 : Tree 11 := .split 0 0x0 1 8 (145555394350447) box17503_2_gram659 box17503_2_gram688
private theorem box17503_2_gram658_checked : box17503_2_gram658.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram657_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram658_run box17503_2_gram658_left_eq box17503_2_gram658_right_eq box17503_2_gram659_checked box17503_2_gram688_checked

def box17503_2_gram771 : Tree 11 := .split 0 0x0 1 8 (145555394350447) box17503_2_gram772 box17503_2_gram785
private theorem box17503_2_gram771_checked : box17503_2_gram771.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram657_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram771_run box17503_2_gram771_left_eq box17503_2_gram771_right_eq box17503_2_gram772_checked box17503_2_gram785_checked

def box17503_2_gram657 : Tree 11 := .split 0 0x0 8 10 (-40569534647558) box17503_2_gram658 box17503_2_gram771
private theorem box17503_2_gram657_checked : box17503_2_gram657.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram656_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram657_run box17503_2_gram657_left_eq box17503_2_gram657_right_eq box17503_2_gram658_checked box17503_2_gram771_checked

def box17503_2_gram824 : Tree 11 := .split 0 0x0 1 10 (169684363381540) box17503_2_gram825 box17503_2_gram858
private theorem box17503_2_gram824_checked : box17503_2_gram824.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram823_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram824_run box17503_2_gram824_left_eq box17503_2_gram824_right_eq box17503_2_gram825_checked box17503_2_gram858_checked

def box17503_2_gram901 : Tree 11 := .split 1 0x8431 1 10 (169684363381540) box17503_2_gram902 box17503_2_gram933
private theorem box17503_2_gram901_checked : box17503_2_gram901.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram823_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram901_run box17503_2_gram901_left_eq box17503_2_gram901_right_eq box17503_2_gram902_checked box17503_2_gram933_checked

def box17503_2_gram823 : Tree 11 := .split 0 0x0 1 8 (145555394350447) box17503_2_gram824 box17503_2_gram901
private theorem box17503_2_gram823_checked : box17503_2_gram823.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram822_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram823_run box17503_2_gram823_left_eq box17503_2_gram823_right_eq box17503_2_gram824_checked box17503_2_gram901_checked

def box17503_2_gram979 : Tree 11 := .split 1 0x91a4 8 10 (-14746568900761) box17503_2_gram980 box17503_2_gram1005
private theorem box17503_2_gram979_checked : box17503_2_gram979.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram978_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram979_run box17503_2_gram979_left_eq box17503_2_gram979_right_eq box17503_2_gram980_checked box17503_2_gram1005_checked

def box17503_2_gram978 : Tree 11 := .split 0 0x0 1 10 (169684363381540) box17503_2_gram979 box17503_2_gram1024
private theorem box17503_2_gram978_checked : box17503_2_gram978.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram942_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram978_run box17503_2_gram978_left_eq box17503_2_gram978_right_eq box17503_2_gram979_checked box17503_2_gram1024_checked

def box17503_2_gram942 : Tree 11 := .split 0 0x0 1 8 (145555394350447) box17503_2_gram943 box17503_2_gram978
private theorem box17503_2_gram942_checked : box17503_2_gram942.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram822_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram942_run box17503_2_gram942_left_eq box17503_2_gram942_right_eq box17503_2_gram943_checked box17503_2_gram978_checked

def box17503_2_gram822 : Tree 11 := .split 1 0xa041 8 10 (-40569534647558) box17503_2_gram823 box17503_2_gram942
private theorem box17503_2_gram822_checked : box17503_2_gram822.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram656_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram822_run box17503_2_gram822_left_eq box17503_2_gram822_right_eq box17503_2_gram823_checked box17503_2_gram942_checked

def box17503_2_gram656 : Tree 11 := .split 0 0x0 1 10 (143861397634743) box17503_2_gram657 box17503_2_gram822
private theorem box17503_2_gram656_checked : box17503_2_gram656.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram624_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram656_run box17503_2_gram656_left_eq box17503_2_gram656_right_eq box17503_2_gram657_checked box17503_2_gram822_checked

def box17503_2_gram624 : Tree 11 := .split 0 0x0 1 8 (95603459572557) box17503_2_gram625 box17503_2_gram656
private theorem box17503_2_gram624_checked : box17503_2_gram624.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram280_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram624_run box17503_2_gram624_left_eq box17503_2_gram624_right_eq box17503_2_gram625_checked box17503_2_gram656_checked

def box17503_2_gram280 : Tree 11 := .split 3 0x91a451a4a041 8 10 (-92215466141151) box17503_2_gram281 box17503_2_gram624
private theorem box17503_2_gram280_checked : box17503_2_gram280.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram280_run box17503_2_gram280_left_eq box17503_2_gram280_right_eq box17503_2_gram281_checked box17503_2_gram624_checked

def box17503_2_gram0 : Tree 11 := .split 11 0x61202130321021303210213032102130321040312130 1 10 (92215466141150) box17503_2_gram1 box17503_2_gram280
private theorem box17503_2_gram0_checked : box17503_2_gram0.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_start = true :=
  Tree.checkToFrom_split_eq box17503_2_gram0_run box17503_2_gram0_left_eq box17503_2_gram0_right_eq box17503_2_gram1_checked box17503_2_gram280_checked

def box17503_2 : CoherenceTree 11 := .box box17503_2_gram0

theorem box17503_2_checked : box17503_2.withAngles row17503Pattern row17503Orientation.signs row17503Cuts
    (fun _ _ => false) (195077464062342, 195507329128337) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17503Pattern) (s := row17503Orientation.signs) (cuts := row17503Cuts)
    (finish := (fun _ _ => false)) (b := (195077464062342, 195507329128337)) (t := box17503_2_gram0)
    box17503_2_start_eq box17503_2_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
