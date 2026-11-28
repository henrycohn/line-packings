module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box10.box19941_10_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box10.box19941_10_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box10.box19941_10_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box10.box19941_10_gram76
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box10.box19941_10_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box10.box19941_10_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box10.box19941_10_gram114
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box10.box19941_10_gram119
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box10.box19941_10_gram126
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box10.box19941_10_gram141
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box10.box19941_10_gram206

/-! # Gram checks for row 19941 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19941_10_gram19 : Tree 12 := .split 0 0x0 1 11 (42338082536305) box19941_10_gram20 box19941_10_gram51
private theorem box19941_10_gram19_checked : box19941_10_gram19.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram19_run box19941_10_gram19_left_eq box19941_10_gram19_right_eq box19941_10_gram20_checked box19941_10_gram51_checked

def box19941_10_gram18 : Tree 12 := .split 0 0x0 4 11 (65692610834925) box19941_10_gram19 box19941_10_gram76
private theorem box19941_10_gram18_checked : box19941_10_gram18.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram18_run box19941_10_gram18_left_eq box19941_10_gram18_right_eq box19941_10_gram19_checked box19941_10_gram76_checked

def box19941_10_gram4 : Tree 12 := .split 0 0x0 3 11 (-159110724029404) box19941_10_gram5 box19941_10_gram18
private theorem box19941_10_gram4_checked : box19941_10_gram4.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram4_run box19941_10_gram4_left_eq box19941_10_gram4_right_eq box19941_10_gram5_checked box19941_10_gram18_checked

def box19941_10_gram94 : Tree 12 := .split 0 0x0 1 11 (89047139133544) box19941_10_gram95 box19941_10_gram114
private theorem box19941_10_gram94_checked : box19941_10_gram94.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram92_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram94_run box19941_10_gram94_left_eq box19941_10_gram94_right_eq box19941_10_gram95_checked box19941_10_gram114_checked

def box19941_10_gram92 : Tree 12 := .split 0 0x0 3 11 (-139258773428301) box19941_10_gram93 box19941_10_gram94
private theorem box19941_10_gram92_checked : box19941_10_gram92.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram91_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram92_run box19941_10_gram92_left_eq box19941_10_gram92_right_eq box19941_10_gram93_checked box19941_10_gram94_checked

def box19941_10_gram91 : Tree 12 := .split 1 0xb731 4 11 (65692610834925) box19941_10_gram92 box19941_10_gram119
private theorem box19941_10_gram91_checked : box19941_10_gram91.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram91_run box19941_10_gram91_left_eq box19941_10_gram91_right_eq box19941_10_gram92_checked box19941_10_gram119_checked

def box19941_10_gram3 : Tree 12 := .split 0 0x0 1 11 (65692610834925) box19941_10_gram4 box19941_10_gram91
private theorem box19941_10_gram3_checked : box19941_10_gram3.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram3_run box19941_10_gram3_left_eq box19941_10_gram3_right_eq box19941_10_gram4_checked box19941_10_gram91_checked

def box19941_10_gram2 : Tree 12 := .split 1 0x93b8 4 11 (112401667432164) box19941_10_gram3 box19941_10_gram126
private theorem box19941_10_gram2_checked : box19941_10_gram2.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram2_run box19941_10_gram2_left_eq box19941_10_gram2_right_eq box19941_10_gram3_checked box19941_10_gram126_checked

def box19941_10_gram1 : Tree 12 := .split 25 0x6571632042103210725321536052603250218230213061203210215321303210215360526032502121303210215321303210 3 11 (-112401667432165) box19941_10_gram2 box19941_10_gram141
private theorem box19941_10_gram1_checked : box19941_10_gram1.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram1_run box19941_10_gram1_left_eq box19941_10_gram1_right_eq box19941_10_gram2_checked box19941_10_gram141_checked

def box19941_10_gram0 : Tree 12 := .split 15 0x213032102153213032102153213032102153213032102153753121303210 1 11 (112401667432164) box19941_10_gram1 box19941_10_gram206
private theorem box19941_10_gram0_checked : box19941_10_gram0.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_start = true :=
  Tree.checkToFrom_split_eq box19941_10_gram0_run box19941_10_gram0_left_eq box19941_10_gram0_right_eq box19941_10_gram1_checked box19941_10_gram206_checked

def box19941_10 : CoherenceTree 12 := .box box19941_10_gram0

theorem box19941_10_checked : box19941_10.withAngles row19941Pattern row19941Orientation.signs row19941Cuts
    (fun _ _ => false) (205635062673177, 205819780626643) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19941Pattern) (s := row19941Orientation.signs) (cuts := row19941Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 205819780626643)) (t := box19941_10_gram0)
    box19941_10_start_eq box19941_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
