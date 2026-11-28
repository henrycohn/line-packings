module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.box12112_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.box12112_15_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.box12112_15_gram86
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.box12112_15_gram142
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.box12112_15_gram177
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.box12112_15_gram206
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.box12112_15_gram227
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.box12112_15_gram262
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.box12112_15_gram265
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.box12112_15_gram328
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.box12112_15_gram334
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.box12112_15_gram361
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.box12112_15_gram380
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.box12112_15_gram383
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.box12112_15_gram421
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.box12112_15_gram445
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.box12112_15_gram473
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.box12112_15_gram496
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.box12112_15_gram514
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.box12112_15_gram525
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.box12112_15_gram552
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.box12112_15_gram577
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.box12112_15_gram614
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.box12112_15_gram637
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.box12112_15_gram679
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.box12112_15_gram696

/-! # Gram checks for row 12112 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12112_15_gram70 : Tree 12 := .split 0 0x0 2 8 (-160479671668762) box12112_15_gram71 box12112_15_gram86
private theorem box12112_15_gram70_checked : box12112_15_gram70.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram69_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram70_run box12112_15_gram70_left_eq box12112_15_gram70_right_eq box12112_15_gram71_checked box12112_15_gram86_checked

def box12112_15_gram176 : Tree 12 := .split 1 0x2130 3 6 (-8386604537509) box12112_15_gram177 box12112_15_gram206
private theorem box12112_15_gram176_checked : box12112_15_gram176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram175_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram176_run box12112_15_gram176_left_eq box12112_15_gram176_right_eq box12112_15_gram177_checked box12112_15_gram206_checked

def box12112_15_gram175 : Tree 12 := .split 0 0x0 2 3 (49707766793048) box12112_15_gram176 box12112_15_gram227
private theorem box12112_15_gram175_checked : box12112_15_gram175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram141_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram175_run box12112_15_gram175_left_eq box12112_15_gram175_right_eq box12112_15_gram176_checked box12112_15_gram227_checked

def box12112_15_gram141 : Tree 12 := .split 1 0x6130 2 8 (-160479671668762) box12112_15_gram142 box12112_15_gram175
private theorem box12112_15_gram141_checked : box12112_15_gram141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram69_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram141_run box12112_15_gram141_left_eq box12112_15_gram141_right_eq box12112_15_gram142_checked box12112_15_gram175_checked

def box12112_15_gram69 : Tree 12 := .split 1 0x6032 3 6 (-32289935085452) box12112_15_gram70 box12112_15_gram141
private theorem box12112_15_gram69_checked : box12112_15_gram69.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram68_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram69_run box12112_15_gram69_left_eq box12112_15_gram69_right_eq box12112_15_gram70_checked box12112_15_gram141_checked

def box12112_15_gram68 : Tree 12 := .split 1 0x3280 2 3 (77726958092976) box12112_15_gram69 box12112_15_gram262
private theorem box12112_15_gram68_checked : box12112_15_gram68.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram67_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram68_run box12112_15_gram68_left_eq box12112_15_gram68_right_eq box12112_15_gram69_checked box12112_15_gram262_checked

def box12112_15_gram333 : Tree 12 := .split 0 0x0 3 6 (-8386604537509) box12112_15_gram334 box12112_15_gram361
private theorem box12112_15_gram333_checked : box12112_15_gram333.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram327_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram333_run box12112_15_gram333_left_eq box12112_15_gram333_right_eq box12112_15_gram334_checked box12112_15_gram361_checked

def box12112_15_gram327 : Tree 12 := .split 0 0x0 2 3 (54195746474102) box12112_15_gram328 box12112_15_gram333
private theorem box12112_15_gram327_checked : box12112_15_gram327.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram326_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram327_run box12112_15_gram327_left_eq box12112_15_gram327_right_eq box12112_15_gram328_checked box12112_15_gram333_checked

def box12112_15_gram326 : Tree 12 := .split 1 0x6130 2 8 (-67952274218334) box12112_15_gram327 box12112_15_gram380
private theorem box12112_15_gram326_checked : box12112_15_gram326.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram264_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram326_run box12112_15_gram326_left_eq box12112_15_gram326_right_eq box12112_15_gram327_checked box12112_15_gram380_checked

def box12112_15_gram264 : Tree 12 := .split 1 0x6032 3 6 (-32289935085452) box12112_15_gram265 box12112_15_gram326
private theorem box12112_15_gram264_checked : box12112_15_gram264.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram263_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram264_run box12112_15_gram264_left_eq box12112_15_gram264_right_eq box12112_15_gram265_checked box12112_15_gram326_checked

def box12112_15_gram263 : Tree 12 := .split 0 0x0 2 3 (86702917455084) box12112_15_gram264 box12112_15_gram383
private theorem box12112_15_gram263_checked : box12112_15_gram263.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram67_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram263_run box12112_15_gram263_left_eq box12112_15_gram263_right_eq box12112_15_gram264_checked box12112_15_gram383_checked

def box12112_15_gram67 : Tree 12 := .split 0 0x0 2 8 (-114215972943548) box12112_15_gram68 box12112_15_gram263
private theorem box12112_15_gram67_checked : box12112_15_gram67.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram67_run box12112_15_gram67_left_eq box12112_15_gram67_right_eq box12112_15_gram68_checked box12112_15_gram263_checked

def box12112_15_gram1 : Tree 12 := .split 0 0x0 3 6 (-80096596181337) box12112_15_gram2 box12112_15_gram67
private theorem box12112_15_gram1_checked : box12112_15_gram1.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram1_run box12112_15_gram1_left_eq box12112_15_gram1_right_eq box12112_15_gram2_checked box12112_15_gram67_checked

def box12112_15_gram472 : Tree 12 := .split 6 0x513272835162653261322130 3 6 (39420056558376) box12112_15_gram473 box12112_15_gram496
private theorem box12112_15_gram472_checked : box12112_15_gram472.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram444_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram472_run box12112_15_gram472_left_eq box12112_15_gram472_right_eq box12112_15_gram473_checked box12112_15_gram496_checked

def box12112_15_gram444 : Tree 12 := .split 0 0x0 2 3 (49707766793048) box12112_15_gram445 box12112_15_gram472
private theorem box12112_15_gram444_checked : box12112_15_gram444.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram420_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram444_run box12112_15_gram444_left_eq box12112_15_gram444_right_eq box12112_15_gram445_checked box12112_15_gram472_checked

def box12112_15_gram420 : Tree 12 := .split 2 0x61306032 2 8 (-160479671668762) box12112_15_gram421 box12112_15_gram444
private theorem box12112_15_gram420_checked : box12112_15_gram420.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram419_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram420_run box12112_15_gram420_left_eq box12112_15_gram420_right_eq box12112_15_gram421_checked box12112_15_gram444_checked

def box12112_15_gram513 : Tree 12 := .split 1 0x6130 2 8 (-160479671668762) box12112_15_gram514 box12112_15_gram525
private theorem box12112_15_gram513_checked : box12112_15_gram513.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram419_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram513_run box12112_15_gram513_left_eq box12112_15_gram513_right_eq box12112_15_gram514_checked box12112_15_gram525_checked

def box12112_15_gram419 : Tree 12 := .split 0 0x0 3 6 (63323387106319) box12112_15_gram420 box12112_15_gram513
private theorem box12112_15_gram419_checked : box12112_15_gram419.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram418_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram419_run box12112_15_gram419_left_eq box12112_15_gram419_right_eq box12112_15_gram420_checked box12112_15_gram513_checked

def box12112_15_gram418 : Tree 12 := .split 1 0x3280 2 3 (77726958092976) box12112_15_gram419 box12112_15_gram552
private theorem box12112_15_gram418_checked : box12112_15_gram418.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram417_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram418_run box12112_15_gram418_left_eq box12112_15_gram418_right_eq box12112_15_gram419_checked box12112_15_gram552_checked

def box12112_15_gram576 : Tree 12 := .split 0 0x0 3 6 (63323387106319) box12112_15_gram577 box12112_15_gram614
private theorem box12112_15_gram576_checked : box12112_15_gram576.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram575_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram576_run box12112_15_gram576_left_eq box12112_15_gram576_right_eq box12112_15_gram577_checked box12112_15_gram614_checked

def box12112_15_gram575 : Tree 12 := .split 1 0x4285 2 3 (86871256808010) box12112_15_gram576 box12112_15_gram637
private theorem box12112_15_gram575_checked : box12112_15_gram575.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram417_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram575_run box12112_15_gram575_left_eq box12112_15_gram575_right_eq box12112_15_gram576_checked box12112_15_gram637_checked

def box12112_15_gram417 : Tree 12 := .split 0 0x0 2 8 (-114215972943548) box12112_15_gram418 box12112_15_gram575
private theorem box12112_15_gram417_checked : box12112_15_gram417.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram416_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram417_run box12112_15_gram417_left_eq box12112_15_gram417_right_eq box12112_15_gram418_checked box12112_15_gram575_checked

def box12112_15_gram678 : Tree 12 := .split 0 0x0 2 8 (-114215972943548) box12112_15_gram679 box12112_15_gram696
private theorem box12112_15_gram678_checked : box12112_15_gram678.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram416_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram678_run box12112_15_gram678_left_eq box12112_15_gram678_right_eq box12112_15_gram679_checked box12112_15_gram696_checked

def box12112_15_gram416 : Tree 12 := .split 0 0x0 3 6 (111130048202205) box12112_15_gram417 box12112_15_gram678
private theorem box12112_15_gram416_checked : box12112_15_gram416.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram416_run box12112_15_gram416_left_eq box12112_15_gram416_right_eq box12112_15_gram417_checked box12112_15_gram678_checked

def box12112_15_gram0 : Tree 12 := .split 3 0xb38740316320 3 6 (15516726010434) box12112_15_gram1 box12112_15_gram416
private theorem box12112_15_gram0_checked : box12112_15_gram0.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_start = true :=
  Tree.checkToFrom_split_eq box12112_15_gram0_run box12112_15_gram0_left_eq box12112_15_gram0_right_eq box12112_15_gram1_checked box12112_15_gram416_checked

def box12112_15 : CoherenceTree 12 := .box box12112_15_gram0

theorem box12112_15_checked : box12112_15.withAngles row12112Pattern row12112Orientation.signs row12112Cuts
    (fun _ _ => false) (206558652440509, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12112Pattern) (s := row12112Orientation.signs) (cuts := row12112Cuts)
    (finish := (fun _ _ => false)) (b := (206558652440509, 206743370393976)) (t := box12112_15_gram0)
    box12112_15_start_eq box12112_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
