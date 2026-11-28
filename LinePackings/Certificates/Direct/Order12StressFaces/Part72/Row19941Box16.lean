module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box16.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box16.box19941_16_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box16.box19941_16_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box16.box19941_16_gram40
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box16.box19941_16_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box16.box19941_16_gram86
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box16.box19941_16_gram109
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box16.box19941_16_gram140
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box16.box19941_16_gram159
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box16.box19941_16_gram184
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box16.box19941_16_gram209
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box16.box19941_16_gram228
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box16.box19941_16_gram229
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box16.box19941_16_gram260

/-! # Gram checks for row 19941 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19941_16_gram39 : Tree 12 := .split 0 0x0 1 11 (45318166141760) box19941_16_gram40 box19941_16_gram63
private theorem box19941_16_gram39_checked : box19941_16_gram39.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram11_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram39_run box19941_16_gram39_left_eq box19941_16_gram39_right_eq box19941_16_gram40_checked box19941_16_gram63_checked

def box19941_16_gram11 : Tree 12 := .split 0 0x0 3 11 (-137666693116436) box19941_16_gram12 box19941_16_gram39
private theorem box19941_16_gram11_checked : box19941_16_gram11.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram10_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram11_run box19941_16_gram11_left_eq box19941_16_gram11_right_eq box19941_16_gram12_checked box19941_16_gram39_checked

def box19941_16_gram10 : Tree 12 := .split 0 0x0 4 11 (68405297885429) box19941_16_gram11 box19941_16_gram86
private theorem box19941_16_gram10_checked : box19941_16_gram10.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram4_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram10_run box19941_16_gram10_left_eq box19941_16_gram10_right_eq box19941_16_gram11_checked box19941_16_gram86_checked

def box19941_16_gram4 : Tree 12 := .split 1 0xb731 3 11 (-160753824860105) box19941_16_gram5 box19941_16_gram10
private theorem box19941_16_gram4_checked : box19941_16_gram4.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram3_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram4_run box19941_16_gram4_left_eq box19941_16_gram4_right_eq box19941_16_gram5_checked box19941_16_gram10_checked

def box19941_16_gram3 : Tree 12 := .split 0 0x0 1 11 (68405297885429) box19941_16_gram4 box19941_16_gram109
private theorem box19941_16_gram3_checked : box19941_16_gram3.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram2_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram3_run box19941_16_gram3_left_eq box19941_16_gram3_right_eq box19941_16_gram4_checked box19941_16_gram109_checked

def box19941_16_gram2 : Tree 12 := .split 1 0x93b8 4 11 (114579561372767) box19941_16_gram3 box19941_16_gram140
private theorem box19941_16_gram2_checked : box19941_16_gram2.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram1_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram2_run box19941_16_gram2_left_eq box19941_16_gram2_right_eq box19941_16_gram3_checked box19941_16_gram140_checked

def box19941_16_gram183 : Tree 12 := .split 0 0x0 4 11 (68405297885429) box19941_16_gram184 box19941_16_gram209
private theorem box19941_16_gram183_checked : box19941_16_gram183.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram182_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram183_run box19941_16_gram183_left_eq box19941_16_gram183_right_eq box19941_16_gram184_checked box19941_16_gram209_checked

def box19941_16_gram182 : Tree 12 := .split 0 0x0 3 11 (-68405297885430) box19941_16_gram183 box19941_16_gram228
private theorem box19941_16_gram182_checked : box19941_16_gram182.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram158_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram182_run box19941_16_gram182_left_eq box19941_16_gram182_right_eq box19941_16_gram183_checked box19941_16_gram228_checked

def box19941_16_gram158 : Tree 12 := .split 0 0x0 1 11 (68405297885429) box19941_16_gram159 box19941_16_gram182
private theorem box19941_16_gram158_checked : box19941_16_gram158.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram157_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram158_run box19941_16_gram158_left_eq box19941_16_gram158_right_eq box19941_16_gram159_checked box19941_16_gram182_checked

def box19941_16_gram157 : Tree 12 := .split 1 0xb083 4 11 (114579561372767) box19941_16_gram158 box19941_16_gram229
private theorem box19941_16_gram157_checked : box19941_16_gram157.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram1_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram157_run box19941_16_gram157_left_eq box19941_16_gram157_right_eq box19941_16_gram158_checked box19941_16_gram229_checked

def box19941_16_gram1 : Tree 12 := .split 25 0x6120421072536153605260325021823021303210215321306320321021532130321021536052502121303210215321303210 3 11 (-114579561372767) box19941_16_gram2 box19941_16_gram157
private theorem box19941_16_gram1_checked : box19941_16_gram1.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram0_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram1_run box19941_16_gram1_left_eq box19941_16_gram1_right_eq box19941_16_gram2_checked box19941_16_gram157_checked

def box19941_16_gram0 : Tree 12 := .split 19 0x2130321021533210213032102153213032102153213032102153213032102153753121303210 1 11 (114579561372767) box19941_16_gram1 box19941_16_gram260
private theorem box19941_16_gram0_checked : box19941_16_gram0.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_start = true :=
  Tree.checkToFrom_split_eq box19941_16_gram0_run box19941_16_gram0_left_eq box19941_16_gram0_right_eq box19941_16_gram1_checked box19941_16_gram260_checked

def box19941_16 : CoherenceTree 12 := .box box19941_16_gram0

theorem box19941_16_checked : box19941_16.withAngles row19941Pattern row19941Orientation.signs row19941Cuts
    (fun _ _ => false) (206743370393976, 206928088347442) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19941Pattern) (s := row19941Orientation.signs) (cuts := row19941Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 206928088347442)) (t := box19941_16_gram0)
    box19941_16_start_eq box19941_16_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
