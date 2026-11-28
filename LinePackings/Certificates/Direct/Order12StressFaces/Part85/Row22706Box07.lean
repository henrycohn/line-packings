module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box07.box22706_7_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box07.box22706_7_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box07.box22706_7_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box07.box22706_7_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box07.box22706_7_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box07.box22706_7_gram44

/-! # Gram checks for row 22706 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22706_7_gram5 : Tree 12 := .split 0 0x0 4 5 (93488898500248) box22706_7_gram6 box22706_7_gram17
private theorem box22706_7_gram5_checked : box22706_7_gram5.checkToFrom row22706Orientation.signs (fun _ => false) box22706_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box22706_7_gram5_run box22706_7_gram5_left_eq box22706_7_gram5_right_eq box22706_7_gram6_checked box22706_7_gram17_checked

def box22706_7_gram3 : Tree 12 := .split 0 0x0 0 5 (163941665322826) box22706_7_gram4 box22706_7_gram5
private theorem box22706_7_gram3_checked : box22706_7_gram3.checkToFrom row22706Orientation.signs (fun _ => false) box22706_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box22706_7_gram3_run box22706_7_gram3_left_eq box22706_7_gram3_right_eq box22706_7_gram4_checked box22706_7_gram5_checked

def box22706_7_gram1 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215321303210 4 5 (70838004121503) box22706_7_gram2 box22706_7_gram3
private theorem box22706_7_gram1_checked : box22706_7_gram1.checkToFrom row22706Orientation.signs (fun _ => false) box22706_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box22706_7_gram1_run box22706_7_gram1_left_eq box22706_7_gram1_right_eq box22706_7_gram2_checked box22706_7_gram3_checked

def box22706_7_gram26 : Tree 12 := .split 14 0x50212130321021532130321021532130321021532130321021532130 4 5 (161441581636485) box22706_7_gram27 box22706_7_gram44
private theorem box22706_7_gram26_checked : box22706_7_gram26.checkToFrom row22706Orientation.signs (fun _ => false) box22706_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box22706_7_gram26_run box22706_7_gram26_left_eq box22706_7_gram26_right_eq box22706_7_gram27_checked box22706_7_gram44_checked

def box22706_7_gram0 : Tree 12 := .split 5 0x85717351853164904390 4 5 (116139792878994) box22706_7_gram1 box22706_7_gram26
private theorem box22706_7_gram0_checked : box22706_7_gram0.checkToFrom row22706Orientation.signs (fun _ => false) box22706_7_start = true :=
  Tree.checkToFrom_split_eq box22706_7_gram0_run box22706_7_gram0_left_eq box22706_7_gram0_right_eq box22706_7_gram1_checked box22706_7_gram26_checked

def box22706_7 : CoherenceTree 12 := .box box22706_7_gram0

theorem box22706_7_checked : box22706_7.withAngles row22706Pattern row22706Orientation.signs row22706Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22706Pattern) (s := row22706Orientation.signs) (cuts := row22706Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box22706_7_gram0)
    box22706_7_start_eq box22706_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
