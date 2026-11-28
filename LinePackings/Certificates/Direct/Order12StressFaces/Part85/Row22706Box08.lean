module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box08.box22706_8_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box08.box22706_8_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box08.box22706_8_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box08.box22706_8_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box08.box22706_8_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box08.box22706_8_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box08.box22706_8_gram52

/-! # Gram checks for row 22706 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22706_8_gram6 : Tree 12 := .split 3 0xa251a341a154 0 5 (185772444242345) box22706_8_gram7 box22706_8_gram10
private theorem box22706_8_gram6_checked : box22706_8_gram6.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box22706_8_gram6_run box22706_8_gram6_left_eq box22706_8_gram6_right_eq box22706_8_gram7_checked box22706_8_gram10_checked

def box22706_8_gram5 : Tree 12 := .split 0 0x0 4 5 (94263702111541) box22706_8_gram6 box22706_8_gram21
private theorem box22706_8_gram5_checked : box22706_8_gram5.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box22706_8_gram5_run box22706_8_gram5_left_eq box22706_8_gram5_right_eq box22706_8_gram6_checked box22706_8_gram21_checked

def box22706_8_gram3 : Tree 12 := .split 0 0x0 0 5 (164432082183782) box22706_8_gram4 box22706_8_gram5
private theorem box22706_8_gram3_checked : box22706_8_gram3.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box22706_8_gram3_run box22706_8_gram3_left_eq box22706_8_gram3_right_eq box22706_8_gram4_checked box22706_8_gram5_checked

def box22706_8_gram1 : Tree 12 := .split 16 0x502121303210215375322130321021532130321021532130321095a421303210 4 5 (71693881273668) box22706_8_gram2 box22706_8_gram3
private theorem box22706_8_gram1_checked : box22706_8_gram1.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box22706_8_gram1_run box22706_8_gram1_left_eq box22706_8_gram1_right_eq box22706_8_gram2_checked box22706_8_gram3_checked

def box22706_8_gram32 : Tree 12 := .split 17 0x32107532502121303210215321303210215321303210215321303210215321303210 4 5 (161973164625161) box22706_8_gram33 box22706_8_gram52
private theorem box22706_8_gram32_checked : box22706_8_gram32.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box22706_8_gram32_run box22706_8_gram32_left_eq box22706_8_gram32_right_eq box22706_8_gram33_checked box22706_8_gram52_checked

def box22706_8_gram0 : Tree 12 := .split 9 0x215385715371735185316490439021303210 4 5 (116833522949415) box22706_8_gram1 box22706_8_gram32
private theorem box22706_8_gram0_checked : box22706_8_gram0.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_start = true :=
  Tree.checkToFrom_split_eq box22706_8_gram0_run box22706_8_gram0_left_eq box22706_8_gram0_right_eq box22706_8_gram1_checked box22706_8_gram32_checked

def box22706_8 : CoherenceTree 12 := .box box22706_8_gram0

theorem box22706_8_checked : box22706_8.withAngles row22706Pattern row22706Orientation.signs row22706Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22706Pattern) (s := row22706Orientation.signs) (cuts := row22706Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box22706_8_gram0)
    box22706_8_start_eq box22706_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
