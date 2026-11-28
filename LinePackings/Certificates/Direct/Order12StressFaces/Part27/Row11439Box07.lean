module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box07.box11439_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box07.box11439_7_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box07.box11439_7_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box07.box11439_7_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box07.box11439_7_gram72

/-! # Gram checks for row 11439 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11439_7_gram14 : Tree 12 := .split 0 0x0 3 5 (-67545793703079) box11439_7_gram15 box11439_7_gram36
private theorem box11439_7_gram14_checked : box11439_7_gram14.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box11439_7_gram14_run box11439_7_gram14_left_eq box11439_7_gram14_right_eq box11439_7_gram15_checked box11439_7_gram36_checked

def box11439_7_gram13 : Tree 12 := .split 0 0x0 0 5 (113188284582429) box11439_7_gram14 box11439_7_gram53
private theorem box11439_7_gram13_checked : box11439_7_gram13.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box11439_7_gram13_run box11439_7_gram13_left_eq box11439_7_gram13_right_eq box11439_7_gram14_checked box11439_7_gram53_checked

def box11439_7_gram12 : Tree 12 := .split 0 0x0 3 10 (-113944985933378) box11439_7_gram13 box11439_7_gram72
private theorem box11439_7_gram12_checked : box11439_7_gram12.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box11439_7_gram12_run box11439_7_gram12_left_eq box11439_7_gram12_right_eq box11439_7_gram13_checked box11439_7_gram72_checked

def box11439_7_gram0 : Tree 12 := .split 5 0x40312130425363723270 3 5 (-113944985933378) box11439_7_gram1 box11439_7_gram12
private theorem box11439_7_gram0_checked : box11439_7_gram0.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_start = true :=
  Tree.checkToFrom_split_eq box11439_7_gram0_run box11439_7_gram0_left_eq box11439_7_gram0_right_eq box11439_7_gram1_checked box11439_7_gram12_checked

def box11439_7 : CoherenceTree 12 := .box box11439_7_gram0

theorem box11439_7_checked : box11439_7.withAngles row11439Pattern row11439Orientation.signs row11439Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11439Pattern) (s := row11439Orientation.signs) (cuts := row11439Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box11439_7_gram0)
    box11439_7_start_eq box11439_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
