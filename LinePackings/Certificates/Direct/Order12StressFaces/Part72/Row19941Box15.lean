module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box15.box19941_15_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box15.box19941_15_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box15.box19941_15_gram38
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box15.box19941_15_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box15.box19941_15_gram72
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box15.box19941_15_gram91
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box15.box19941_15_gram122
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box15.box19941_15_gram138
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box15.box19941_15_gram195
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box15.box19941_15_gram225
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box15.box19941_15_gram260

/-! # Gram checks for row 19941 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19941_15_gram37 : Tree 12 := .split 0 0x0 3 11 (-137347822306155) box19941_15_gram38 box19941_15_gram51
private theorem box19941_15_gram37_checked : box19941_15_gram37.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram37_run box19941_15_gram37_left_eq box19941_15_gram37_right_eq box19941_15_gram38_checked box19941_15_gram51_checked

def box19941_15_gram11 : Tree 12 := .split 0 0x0 1 11 (44820424855727) box19941_15_gram12 box19941_15_gram37
private theorem box19941_15_gram11_checked : box19941_15_gram11.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram11_run box19941_15_gram11_left_eq box19941_15_gram11_right_eq box19941_15_gram12_checked box19941_15_gram37_checked

def box19941_15_gram10 : Tree 12 := .split 0 0x0 4 11 (67952274218334) box19941_15_gram11 box19941_15_gram72
private theorem box19941_15_gram10_checked : box19941_15_gram10.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram10_run box19941_15_gram10_left_eq box19941_15_gram10_right_eq box19941_15_gram11_checked box19941_15_gram72_checked

def box19941_15_gram4 : Tree 12 := .split 0 0x0 3 11 (-160479671668762) box19941_15_gram5 box19941_15_gram10
private theorem box19941_15_gram4_checked : box19941_15_gram4.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram4_run box19941_15_gram4_left_eq box19941_15_gram4_right_eq box19941_15_gram5_checked box19941_15_gram10_checked

def box19941_15_gram3 : Tree 12 := .split 0 0x0 1 11 (67952274218334) box19941_15_gram4 box19941_15_gram91
private theorem box19941_15_gram3_checked : box19941_15_gram3.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram3_run box19941_15_gram3_left_eq box19941_15_gram3_right_eq box19941_15_gram4_checked box19941_15_gram91_checked

def box19941_15_gram2 : Tree 12 := .split 1 0x93b8 4 11 (114215972943548) box19941_15_gram3 box19941_15_gram122
private theorem box19941_15_gram2_checked : box19941_15_gram2.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram2_run box19941_15_gram2_left_eq box19941_15_gram2_right_eq box19941_15_gram3_checked box19941_15_gram122_checked

def box19941_15_gram137 : Tree 12 := .split 1 0xb083 4 11 (114215972943548) box19941_15_gram138 box19941_15_gram195
private theorem box19941_15_gram137_checked : box19941_15_gram137.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram137_run box19941_15_gram137_left_eq box19941_15_gram137_right_eq box19941_15_gram138_checked box19941_15_gram195_checked

def box19941_15_gram1 : Tree 12 := .split 25 0x6571632082302130612042103210615321536052753270326032502121303210215321303210215321303210215321303210 3 11 (-114215972943548) box19941_15_gram2 box19941_15_gram137
private theorem box19941_15_gram1_checked : box19941_15_gram1.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram1_run box19941_15_gram1_left_eq box19941_15_gram1_right_eq box19941_15_gram2_checked box19941_15_gram137_checked

def box19941_15_gram224 : Tree 12 := .split 28 0x65716320612060527532603250212130321072536153215321306320321021532130321021532130321021536052b351b251502121303210 4 11 (114215972943548) box19941_15_gram225 box19941_15_gram260
private theorem box19941_15_gram224_checked : box19941_15_gram224.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram224_run box19941_15_gram224_left_eq box19941_15_gram224_right_eq box19941_15_gram225_checked box19941_15_gram260_checked

def box19941_15_gram0 : Tree 12 := .split 14 0x21303210215332102153213032102153213032102153753121303210 1 11 (114215972943548) box19941_15_gram1 box19941_15_gram224
private theorem box19941_15_gram0_checked : box19941_15_gram0.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_start = true :=
  Tree.checkToFrom_split_eq box19941_15_gram0_run box19941_15_gram0_left_eq box19941_15_gram0_right_eq box19941_15_gram1_checked box19941_15_gram224_checked

def box19941_15 : CoherenceTree 12 := .box box19941_15_gram0

theorem box19941_15_checked : box19941_15.withAngles row19941Pattern row19941Orientation.signs row19941Cuts
    (fun _ _ => false) (206558652440509, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19941Pattern) (s := row19941Orientation.signs) (cuts := row19941Cuts)
    (finish := (fun _ _ => false)) (b := (206558652440509, 206743370393976)) (t := box19941_15_gram0)
    box19941_15_start_eq box19941_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
