module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.box12112_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.box12112_14_gram69
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.box12112_14_gram86
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.box12112_14_gram140
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.box12112_14_gram175
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.box12112_14_gram204
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.box12112_14_gram221
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.box12112_14_gram254
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.box12112_14_gram257
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.box12112_14_gram316
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.box12112_14_gram321
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.box12112_14_gram364
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.box12112_14_gram367
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.box12112_14_gram405
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.box12112_14_gram429
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.box12112_14_gram456
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.box12112_14_gram494
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.box12112_14_gram505
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.box12112_14_gram530
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.box12112_14_gram554
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.box12112_14_gram613
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.box12112_14_gram654

/-! # Gram checks for row 12112 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12112_14_gram68 : Tree 12 := .split 1 0xb263 2 8 (-160205639698577) box12112_14_gram69 box12112_14_gram86
private theorem box12112_14_gram68_checked : box12112_14_gram68.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram67_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram68_run box12112_14_gram68_left_eq box12112_14_gram68_right_eq box12112_14_gram69_checked box12112_14_gram86_checked

def box12112_14_gram174 : Tree 12 := .split 1 0x2130 3 6 (-8825760515265) box12112_14_gram175 box12112_14_gram204
private theorem box12112_14_gram174_checked : box12112_14_gram174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram173_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram174_run box12112_14_gram174_left_eq box12112_14_gram174_right_eq box12112_14_gram175_checked box12112_14_gram204_checked

def box12112_14_gram173 : Tree 12 := .split 0 0x0 2 3 (49427529113072) box12112_14_gram174 box12112_14_gram221
private theorem box12112_14_gram173_checked : box12112_14_gram173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram139_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram173_run box12112_14_gram173_left_eq box12112_14_gram173_right_eq box12112_14_gram174_checked box12112_14_gram221_checked

def box12112_14_gram139 : Tree 12 := .split 1 0x6130 2 8 (-160205639698577) box12112_14_gram140 box12112_14_gram173
private theorem box12112_14_gram139_checked : box12112_14_gram139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram67_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram139_run box12112_14_gram139_left_eq box12112_14_gram139_right_eq box12112_14_gram140_checked box12112_14_gram173_checked

def box12112_14_gram67 : Tree 12 := .split 1 0x6032 3 6 (-32757361954795) box12112_14_gram68 box12112_14_gram139
private theorem box12112_14_gram67_checked : box12112_14_gram67.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram66_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram67_run box12112_14_gram67_left_eq box12112_14_gram67_right_eq box12112_14_gram68_checked box12112_14_gram139_checked

def box12112_14_gram66 : Tree 12 := .split 1 0x3280 2 3 (77708456753364) box12112_14_gram67 box12112_14_gram254
private theorem box12112_14_gram66_checked : box12112_14_gram66.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram65_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram66_run box12112_14_gram66_left_eq box12112_14_gram66_right_eq box12112_14_gram67_checked box12112_14_gram254_checked

def box12112_14_gram315 : Tree 12 := .split 0 0x0 2 3 (53721488969402) box12112_14_gram316 box12112_14_gram321
private theorem box12112_14_gram315_checked : box12112_14_gram315.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram314_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram315_run box12112_14_gram315_left_eq box12112_14_gram315_right_eq box12112_14_gram316_checked box12112_14_gram321_checked

def box12112_14_gram314 : Tree 12 := .split 1 0x6130 2 8 (-67499614214713) box12112_14_gram315 box12112_14_gram364
private theorem box12112_14_gram314_checked : box12112_14_gram314.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram256_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram314_run box12112_14_gram314_left_eq box12112_14_gram314_right_eq box12112_14_gram315_checked box12112_14_gram364_checked

def box12112_14_gram256 : Tree 12 := .split 1 0x6032 3 6 (-32757361954795) box12112_14_gram257 box12112_14_gram314
private theorem box12112_14_gram256_checked : box12112_14_gram256.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram255_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram256_run box12112_14_gram256_left_eq box12112_14_gram256_right_eq box12112_14_gram257_checked box12112_14_gram314_checked

def box12112_14_gram255 : Tree 12 := .split 0 0x0 2 3 (86296376466024) box12112_14_gram256 box12112_14_gram367
private theorem box12112_14_gram255_checked : box12112_14_gram255.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram65_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram255_run box12112_14_gram255_left_eq box12112_14_gram255_right_eq box12112_14_gram256_checked box12112_14_gram367_checked

def box12112_14_gram65 : Tree 12 := .split 0 0x0 2 8 (-113852626956645) box12112_14_gram66 box12112_14_gram255
private theorem box12112_14_gram65_checked : box12112_14_gram65.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram65_run box12112_14_gram65_left_eq box12112_14_gram65_right_eq box12112_14_gram66_checked box12112_14_gram255_checked

def box12112_14_gram1 : Tree 12 := .split 0 0x0 3 6 (-80620564833855) box12112_14_gram2 box12112_14_gram65
private theorem box12112_14_gram1_checked : box12112_14_gram1.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram1_run box12112_14_gram1_left_eq box12112_14_gram1_right_eq box12112_14_gram2_checked box12112_14_gram65_checked

def box12112_14_gram428 : Tree 12 := .split 0 0x0 2 3 (49427529113072) box12112_14_gram429 box12112_14_gram456
private theorem box12112_14_gram428_checked : box12112_14_gram428.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram404_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram428_run box12112_14_gram428_left_eq box12112_14_gram428_right_eq box12112_14_gram429_checked box12112_14_gram456_checked

def box12112_14_gram404 : Tree 12 := .split 2 0x61306032 2 8 (-160205639698577) box12112_14_gram405 box12112_14_gram428
private theorem box12112_14_gram404_checked : box12112_14_gram404.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram403_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram404_run box12112_14_gram404_left_eq box12112_14_gram404_right_eq box12112_14_gram405_checked box12112_14_gram428_checked

def box12112_14_gram493 : Tree 12 := .split 1 0x6130 2 8 (-160205639698577) box12112_14_gram494 box12112_14_gram505
private theorem box12112_14_gram493_checked : box12112_14_gram493.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram403_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram493_run box12112_14_gram493_left_eq box12112_14_gram493_right_eq box12112_14_gram494_checked box12112_14_gram505_checked

def box12112_14_gram403 : Tree 12 := .split 0 0x0 3 6 (62969043803326) box12112_14_gram404 box12112_14_gram493
private theorem box12112_14_gram403_checked : box12112_14_gram403.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram402_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram403_run box12112_14_gram403_left_eq box12112_14_gram403_right_eq box12112_14_gram404_checked box12112_14_gram493_checked

def box12112_14_gram402 : Tree 12 := .split 1 0x3280 2 3 (77708456753364) box12112_14_gram403 box12112_14_gram530
private theorem box12112_14_gram402_checked : box12112_14_gram402.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram401_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram402_run box12112_14_gram402_left_eq box12112_14_gram402_right_eq box12112_14_gram403_checked box12112_14_gram530_checked

def box12112_14_gram553 : Tree 12 := .split 1 0x4285 2 3 (86464473139686) box12112_14_gram554 box12112_14_gram613
private theorem box12112_14_gram553_checked : box12112_14_gram553.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram401_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram553_run box12112_14_gram553_left_eq box12112_14_gram553_right_eq box12112_14_gram554_checked box12112_14_gram613_checked

def box12112_14_gram401 : Tree 12 := .split 0 0x0 2 8 (-113852626956645) box12112_14_gram402 box12112_14_gram553
private theorem box12112_14_gram401_checked : box12112_14_gram401.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram400_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram401_run box12112_14_gram401_left_eq box12112_14_gram401_right_eq box12112_14_gram402_checked box12112_14_gram553_checked

def box12112_14_gram400 : Tree 12 := .split 0 0x0 3 6 (110832246682387) box12112_14_gram401 box12112_14_gram654
private theorem box12112_14_gram400_checked : box12112_14_gram400.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram400_run box12112_14_gram400_left_eq box12112_14_gram400_right_eq box12112_14_gram401_checked box12112_14_gram654_checked

def box12112_14_gram0 : Tree 12 := .split 3 0xb38740316320 3 6 (15105840924266) box12112_14_gram1 box12112_14_gram400
private theorem box12112_14_gram0_checked : box12112_14_gram0.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_start = true :=
  Tree.checkToFrom_split_eq box12112_14_gram0_run box12112_14_gram0_left_eq box12112_14_gram0_right_eq box12112_14_gram1_checked box12112_14_gram400_checked

def box12112_14 : CoherenceTree 12 := .box box12112_14_gram0

theorem box12112_14_checked : box12112_14.withAngles row12112Pattern row12112Orientation.signs row12112Cuts
    (fun _ _ => false) (206373934487043, 206558652440509) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12112Pattern) (s := row12112Orientation.signs) (cuts := row12112Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206558652440509)) (t := box12112_14_gram0)
    box12112_14_start_eq box12112_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
