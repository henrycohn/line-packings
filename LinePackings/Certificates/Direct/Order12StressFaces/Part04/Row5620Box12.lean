module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.box5620_12_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.box5620_12_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.box5620_12_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.box5620_12_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.box5620_12_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.box5620_12_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.box5620_12_gram72
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.box5620_12_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.box5620_12_gram96
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.box5620_12_gram103
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.box5620_12_gram109
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.box5620_12_gram111
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.box5620_12_gram130
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.box5620_12_gram147
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.box5620_12_gram148
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.box5620_12_gram161
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.box5620_12_gram168

/-! # Gram checks for row 5620 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5620_12_gram7 : Tree 12 := .split 3 0x726383967693 7 9 (-185840251373118) box5620_12_gram8 box5620_12_gram21
private theorem box5620_12_gram7_checked : box5620_12_gram7.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram7_run box5620_12_gram7_left_eq box5620_12_gram7_right_eq box5620_12_gram8_checked box5620_12_gram21_checked

def box5620_12_gram5 : Tree 12 := .split 0 0x0 3 9 (-169065326149349) box5620_12_gram6 box5620_12_gram7
private theorem box5620_12_gram5_checked : box5620_12_gram5.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram5_run box5620_12_gram5_left_eq box5620_12_gram5_right_eq box5620_12_gram6_checked box5620_12_gram7_checked

def box5620_12_gram4 : Tree 12 := .split 0 0x0 1 9 (67567393683294) box5620_12_gram5 box5620_12_gram44
private theorem box5620_12_gram4_checked : box5620_12_gram4.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram4_run box5620_12_gram4_left_eq box5620_12_gram4_right_eq box5620_12_gram5_checked box5620_12_gram44_checked

def box5620_12_gram48 : Tree 12 := .split 1 0x8396 7 9 (-140339654262072) box5620_12_gram49 box5620_12_gram72
private theorem box5620_12_gram48_checked : box5620_12_gram48.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram46_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram48_run box5620_12_gram48_left_eq box5620_12_gram48_right_eq box5620_12_gram49_checked box5620_12_gram72_checked

def box5620_12_gram46 : Tree 12 := .split 0 0x0 3 9 (-169065326149349) box5620_12_gram47 box5620_12_gram48
private theorem box5620_12_gram46_checked : box5620_12_gram46.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram45_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram46_run box5620_12_gram46_left_eq box5620_12_gram46_right_eq box5620_12_gram47_checked box5620_12_gram48_checked

def box5620_12_gram45 : Tree 12 := .split 1 0x7263 1 9 (67567393683294) box5620_12_gram46 box5620_12_gram95
private theorem box5620_12_gram45_checked : box5620_12_gram45.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram45_run box5620_12_gram45_left_eq box5620_12_gram45_right_eq box5620_12_gram46_checked box5620_12_gram95_checked

def box5620_12_gram3 : Tree 12 := .split 1 0x9843 7 9 (-163089952817595) box5620_12_gram4 box5620_12_gram45
private theorem box5620_12_gram3_checked : box5620_12_gram3.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram3_run box5620_12_gram3_left_eq box5620_12_gram3_right_eq box5620_12_gram4_checked box5620_12_gram45_checked

def box5620_12_gram2 : Tree 12 := .split 0 0x0 3 9 (-129540102370058) box5620_12_gram3 box5620_12_gram96
private theorem box5620_12_gram2_checked : box5620_12_gram2.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram2_run box5620_12_gram2_left_eq box5620_12_gram2_right_eq box5620_12_gram3_checked box5620_12_gram96_checked

def box5620_12_gram1 : Tree 12 := .split 22 0x3210826391622130321093623261213032106032326121303210326121303210326121303210326121303210 1 9 (108546625882130) box5620_12_gram2 box5620_12_gram103
private theorem box5620_12_gram1_checked : box5620_12_gram1.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram1_run box5620_12_gram1_left_eq box5620_12_gram1_right_eq box5620_12_gram2_checked box5620_12_gram103_checked

def box5620_12_gram110 : Tree 12 := .split 1 0x9063 7 9 (-94839057151027) box5620_12_gram111 box5620_12_gram130
private theorem box5620_12_gram110_checked : box5620_12_gram110.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram108_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram110_run box5620_12_gram110_left_eq box5620_12_gram110_right_eq box5620_12_gram111_checked box5620_12_gram130_checked

def box5620_12_gram108 : Tree 12 := .split 0 0x0 3 9 (-169065326149349) box5620_12_gram109 box5620_12_gram110
private theorem box5620_12_gram108_checked : box5620_12_gram108.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram107_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram108_run box5620_12_gram108_left_eq box5620_12_gram108_right_eq box5620_12_gram109_checked box5620_12_gram110_checked

def box5620_12_gram107 : Tree 12 := .split 0 0x0 1 9 (67551030045803) box5620_12_gram108 box5620_12_gram147
private theorem box5620_12_gram107_checked : box5620_12_gram107.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram106_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram107_run box5620_12_gram107_left_eq box5620_12_gram107_right_eq box5620_12_gram108_checked box5620_12_gram147_checked

def box5620_12_gram106 : Tree 12 := .split 2 0x72639843 7 9 (-72088758595504) box5620_12_gram107 box5620_12_gram148
private theorem box5620_12_gram106_checked : box5620_12_gram106.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram105_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram106_run box5620_12_gram106_left_eq box5620_12_gram106_right_eq box5620_12_gram107_checked box5620_12_gram148_checked

def box5620_12_gram105 : Tree 12 := .split 0 0x0 3 9 (-129540102370058) box5620_12_gram106 box5620_12_gram161
private theorem box5620_12_gram105_checked : box5620_12_gram105.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram104_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram105_run box5620_12_gram105_left_eq box5620_12_gram105_right_eq box5620_12_gram106_checked box5620_12_gram161_checked

def box5620_12_gram104 : Tree 12 := .split 22 0x8263936232102130321032612130321091623261213032103261213032106032326121303210326121303210 1 9 (108546625882130) box5620_12_gram105 box5620_12_gram168
private theorem box5620_12_gram104_checked : box5620_12_gram104.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram104_run box5620_12_gram104_left_eq box5620_12_gram104_right_eq box5620_12_gram105_checked box5620_12_gram168_checked

def box5620_12_gram0 : Tree 12 := .split 6 0x326121303210326121306592 7 9 (-117589355706549) box5620_12_gram1 box5620_12_gram104
private theorem box5620_12_gram0_checked : box5620_12_gram0.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_start = true :=
  Tree.checkToFrom_split_eq box5620_12_gram0_run box5620_12_gram0_left_eq box5620_12_gram0_right_eq box5620_12_gram1_checked box5620_12_gram104_checked

def box5620_12 : CoherenceTree 12 := .box box5620_12_gram0

theorem box5620_12_checked : box5620_12.withAngles row5620Pattern row5620Orientation.signs row5620Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5620Pattern) (s := row5620Orientation.signs) (cuts := row5620Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box5620_12_gram0)
    box5620_12_start_eq box5620_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
