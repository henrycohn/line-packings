module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box12.box5674_12_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box12.box5674_12_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box12.box5674_12_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box12.box5674_12_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box12.box5674_12_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box12.box5674_12_gram62
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box12.box5674_12_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box12.box5674_12_gram94
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box12.box5674_12_gram109
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box12.box5674_12_gram146

/-! # Gram checks for row 5674 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5674_12_gram13 : Tree 12 := .split 2 0x72637693 1 9 (67567393683294) box5674_12_gram14 box5674_12_gram33
private theorem box5674_12_gram13_checked : box5674_12_gram13.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box5674_12_gram13_run box5674_12_gram13_left_eq box5674_12_gram13_right_eq box5674_12_gram14_checked box5674_12_gram33_checked

def box5674_12_gram3 : Tree 12 := .split 0 0x0 7 9 (-163089952817595) box5674_12_gram4 box5674_12_gram13
private theorem box5674_12_gram3_checked : box5674_12_gram3.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box5674_12_gram3_run box5674_12_gram3_left_eq box5674_12_gram3_right_eq box5674_12_gram4_checked box5674_12_gram13_checked

def box5674_12_gram2 : Tree 12 := .split 0 0x0 3 9 (-129540102370058) box5674_12_gram3 box5674_12_gram44
private theorem box5674_12_gram2_checked : box5674_12_gram2.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box5674_12_gram2_run box5674_12_gram2_left_eq box5674_12_gram2_right_eq box5674_12_gram3_checked box5674_12_gram44_checked

def box5674_12_gram1 : Tree 12 := .split 20 0x32109162213032106032326121303210326121303210326121303210326121303210326121303210 1 9 (108546625882130) box5674_12_gram2 box5674_12_gram55
private theorem box5674_12_gram1_checked : box5674_12_gram1.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box5674_12_gram1_run box5674_12_gram1_left_eq box5674_12_gram1_right_eq box5674_12_gram2_checked box5674_12_gram55_checked

def box5674_12_gram61 : Tree 12 := .split 0 0x0 1 9 (67551030045803) box5674_12_gram62 box5674_12_gram85
private theorem box5674_12_gram61_checked : box5674_12_gram61.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram60_left = true :=
  Tree.checkToFrom_split_eq box5674_12_gram61_run box5674_12_gram61_left_eq box5674_12_gram61_right_eq box5674_12_gram62_checked box5674_12_gram85_checked

def box5674_12_gram60 : Tree 12 := .split 0 0x0 7 9 (-72088758595504) box5674_12_gram61 box5674_12_gram94
private theorem box5674_12_gram60_checked : box5674_12_gram60.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram59_left = true :=
  Tree.checkToFrom_split_eq box5674_12_gram60_run box5674_12_gram60_left_eq box5674_12_gram60_right_eq box5674_12_gram61_checked box5674_12_gram94_checked

def box5674_12_gram59 : Tree 12 := .split 0 0x0 3 9 (-129540102370058) box5674_12_gram60 box5674_12_gram109
private theorem box5674_12_gram59_checked : box5674_12_gram59.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram58_left = true :=
  Tree.checkToFrom_split_eq box5674_12_gram59_run box5674_12_gram59_left_eq box5674_12_gram59_right_eq box5674_12_gram60_checked box5674_12_gram109_checked

def box5674_12_gram58 : Tree 12 := .split 21 0x603272303210916221303210326121303210326121303210326121303210326121303210326121303210 1 9 (108546625882130) box5674_12_gram59 box5674_12_gram146
private theorem box5674_12_gram58_checked : box5674_12_gram58.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box5674_12_gram58_run box5674_12_gram58_left_eq box5674_12_gram58_right_eq box5674_12_gram59_checked box5674_12_gram146_checked

def box5674_12_gram0 : Tree 12 := .split 5 0xa295b163659232612130 7 9 (-117589355706549) box5674_12_gram1 box5674_12_gram58
private theorem box5674_12_gram0_checked : box5674_12_gram0.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_start = true :=
  Tree.checkToFrom_split_eq box5674_12_gram0_run box5674_12_gram0_left_eq box5674_12_gram0_right_eq box5674_12_gram1_checked box5674_12_gram58_checked

def box5674_12 : CoherenceTree 12 := .box box5674_12_gram0

theorem box5674_12_checked : box5674_12.withAngles row5674Pattern row5674Orientation.signs row5674Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5674Pattern) (s := row5674Orientation.signs) (cuts := row5674Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box5674_12_gram0)
    box5674_12_start_eq box5674_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
