module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box17.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box17.box23860_17_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box17.box23860_17_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box17.box23860_17_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box17.box23860_17_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box17.box23860_17_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box17.box23860_17_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box17.box23860_17_gram80

/-! # Gram checks for row 23860 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23860_17_gram6 : Tree 12 := .split 6 0x4321425354b1425121303210 0 5 (186592525021773) box23860_17_gram7 box23860_17_gram20
private theorem box23860_17_gram6_checked : box23860_17_gram6.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram5_left = true :=
  Tree.checkToFrom_split_eq box23860_17_gram6_run box23860_17_gram6_left_eq box23860_17_gram6_right_eq box23860_17_gram7_checked box23860_17_gram20_checked

def box23860_17_gram5 : Tree 12 := .split 7 0x2153213032102130321021535310 1 11 (91514319053326) box23860_17_gram6 box23860_17_gram35
private theorem box23860_17_gram5_checked : box23860_17_gram5.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram3_right = true :=
  Tree.checkToFrom_split_eq box23860_17_gram5_run box23860_17_gram5_left_eq box23860_17_gram5_right_eq box23860_17_gram6_checked box23860_17_gram35_checked

def box23860_17_gram3 : Tree 12 := .split 3 0x4381845154b1 0 5 (166072243742638) box23860_17_gram4 box23860_17_gram5
private theorem box23860_17_gram3_checked : box23860_17_gram3.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram1_right = true :=
  Tree.checkToFrom_split_eq box23860_17_gram3_run box23860_17_gram3_left_eq box23860_17_gram3_right_eq box23860_17_gram4_checked box23860_17_gram5_checked

def box23860_17_gram1 : Tree 12 := .split 9 0x502121303210215321303210215321303210 1 11 (68600872098114) box23860_17_gram2 box23860_17_gram3
private theorem box23860_17_gram1_checked : box23860_17_gram1.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram0_left = true :=
  Tree.checkToFrom_split_eq box23860_17_gram1_run box23860_17_gram1_left_eq box23860_17_gram1_right_eq box23860_17_gram2_checked box23860_17_gram3_checked

def box23860_17_gram58 : Tree 12 := .split 14 0x50213210215321303210215321303210215321303210215321303210 1 11 (160254659918962) box23860_17_gram59 box23860_17_gram80
private theorem box23860_17_gram58_checked : box23860_17_gram58.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram0_right = true :=
  Tree.checkToFrom_split_eq box23860_17_gram58_run box23860_17_gram58_left_eq box23860_17_gram58_right_eq box23860_17_gram59_checked box23860_17_gram80_checked

def box23860_17_gram0 : Tree 12 := .split 10 0x215321303210215321303210215321303210b185 1 11 (114427766008538) box23860_17_gram1 box23860_17_gram58
private theorem box23860_17_gram0_checked : box23860_17_gram0.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_start = true :=
  Tree.checkToFrom_split_eq box23860_17_gram0_run box23860_17_gram0_left_eq box23860_17_gram0_right_eq box23860_17_gram1_checked box23860_17_gram58_checked

def box23860_17 : CoherenceTree 12 := .box box23860_17_gram0

theorem box23860_17_checked : box23860_17.withAngles row23860Pattern row23860Orientation.signs row23860Cuts
    (fun _ _ => false) (206928088347442, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23860Pattern) (s := row23860Orientation.signs) (cuts := row23860Cuts)
    (finish := (fun _ _ => false)) (b := (206928088347442, 207112806300908)) (t := box23860_17_gram0)
    box23860_17_start_eq box23860_17_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
