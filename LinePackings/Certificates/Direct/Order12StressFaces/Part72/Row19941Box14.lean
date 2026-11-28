module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box14.box19941_14_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box14.box19941_14_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box14.box19941_14_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box14.box19941_14_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box14.box19941_14_gram90
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box14.box19941_14_gram117
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box14.box19941_14_gram122
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box14.box19941_14_gram137
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box14.box19941_14_gram214

/-! # Gram checks for row 19941 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19941_14_gram11 : Tree 12 := .split 0 0x0 1 11 (44323107843746) box19941_14_gram12 box19941_14_gram37
private theorem box19941_14_gram11_checked : box19941_14_gram11.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram11_run box19941_14_gram11_left_eq box19941_14_gram11_right_eq box19941_14_gram12_checked box19941_14_gram37_checked

def box19941_14_gram10 : Tree 12 := .split 0 0x0 4 11 (67499614214712) box19941_14_gram11 box19941_14_gram70
private theorem box19941_14_gram10_checked : box19941_14_gram10.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram10_run box19941_14_gram10_left_eq box19941_14_gram10_right_eq box19941_14_gram11_checked box19941_14_gram70_checked

def box19941_14_gram4 : Tree 12 := .split 0 0x0 3 11 (-160205639698577) box19941_14_gram5 box19941_14_gram10
private theorem box19941_14_gram4_checked : box19941_14_gram4.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram4_run box19941_14_gram4_left_eq box19941_14_gram4_right_eq box19941_14_gram5_checked box19941_14_gram10_checked

def box19941_14_gram89 : Tree 12 := .split 1 0xb731 4 11 (67499614214712) box19941_14_gram90 box19941_14_gram117
private theorem box19941_14_gram89_checked : box19941_14_gram89.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram89_run box19941_14_gram89_left_eq box19941_14_gram89_right_eq box19941_14_gram90_checked box19941_14_gram117_checked

def box19941_14_gram3 : Tree 12 := .split 0 0x0 1 11 (67499614214712) box19941_14_gram4 box19941_14_gram89
private theorem box19941_14_gram3_checked : box19941_14_gram3.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram3_run box19941_14_gram3_left_eq box19941_14_gram3_right_eq box19941_14_gram4_checked box19941_14_gram89_checked

def box19941_14_gram2 : Tree 12 := .split 1 0x93b8 4 11 (113852626956644) box19941_14_gram3 box19941_14_gram122
private theorem box19941_14_gram2_checked : box19941_14_gram2.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram2_run box19941_14_gram2_left_eq box19941_14_gram2_right_eq box19941_14_gram3_checked box19941_14_gram122_checked

def box19941_14_gram1 : Tree 12 := .split 24 0x632082302130421032107253615321532130612032102153213032102153605275326032502121303210215321303210 3 11 (-113852626956645) box19941_14_gram2 box19941_14_gram137
private theorem box19941_14_gram1_checked : box19941_14_gram1.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram1_run box19941_14_gram1_left_eq box19941_14_gram1_right_eq box19941_14_gram2_checked box19941_14_gram137_checked

def box19941_14_gram0 : Tree 12 := .split 29 0x21532130321021532130321021532130321021532130321021532130321021532130321021532130321021532130321021533251753121303210 1 11 (113852626956644) box19941_14_gram1 box19941_14_gram214
private theorem box19941_14_gram0_checked : box19941_14_gram0.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_start = true :=
  Tree.checkToFrom_split_eq box19941_14_gram0_run box19941_14_gram0_left_eq box19941_14_gram0_right_eq box19941_14_gram1_checked box19941_14_gram214_checked

def box19941_14 : CoherenceTree 12 := .box box19941_14_gram0

theorem box19941_14_checked : box19941_14.withAngles row19941Pattern row19941Orientation.signs row19941Cuts
    (fun _ _ => false) (206373934487043, 206558652440509) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19941Pattern) (s := row19941Orientation.signs) (cuts := row19941Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206558652440509)) (t := box19941_14_gram0)
    box19941_14_start_eq box19941_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
