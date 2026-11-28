module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box14.box11986_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box14.box11986_14_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box14.box11986_14_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box14.box11986_14_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box14.box11986_14_gram52
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box14.box11986_14_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box14.box11986_14_gram64

/-! # Gram checks for row 11986 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11986_14_gram42 : Tree 12 := .split 0 0x0 0 10 (120609980955283) box11986_14_gram43 box11986_14_gram52
private theorem box11986_14_gram42_checked : box11986_14_gram42.checkToFrom row11986Orientation.signs (fun _ => false) box11986_14_gram41_left = true :=
  Tree.checkToFrom_split_eq box11986_14_gram42_run box11986_14_gram42_left_eq box11986_14_gram42_right_eq box11986_14_gram43_checked box11986_14_gram52_checked

def box11986_14_gram41 : Tree 12 := .split 2 0xa130a310 0 5 (133861382835939) box11986_14_gram42 box11986_14_gram63
private theorem box11986_14_gram41_checked : box11986_14_gram41.checkToFrom row11986Orientation.signs (fun _ => false) box11986_14_gram31_right = true :=
  Tree.checkToFrom_split_eq box11986_14_gram41_run box11986_14_gram41_left_eq box11986_14_gram41_right_eq box11986_14_gram42_checked box11986_14_gram63_checked

def box11986_14_gram31 : Tree 12 := .split 0 0x0 0 10 (102866092797839) box11986_14_gram32 box11986_14_gram41
private theorem box11986_14_gram31_checked : box11986_14_gram31.checkToFrom row11986Orientation.signs (fun _ => false) box11986_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box11986_14_gram31_run box11986_14_gram31_left_eq box11986_14_gram31_right_eq box11986_14_gram32_checked box11986_14_gram41_checked

def box11986_14_gram30 : Tree 12 := .split 2 0x81707053 0 10 (138353869112728) box11986_14_gram31 box11986_14_gram64
private theorem box11986_14_gram30_checked : box11986_14_gram30.checkToFrom row11986Orientation.signs (fun _ => false) box11986_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box11986_14_gram30_run box11986_14_gram30_left_eq box11986_14_gram30_right_eq box11986_14_gram31_checked box11986_14_gram64_checked

def box11986_14_gram16 : Tree 12 := .split 0 0x0 0 5 (102645823534564) box11986_14_gram17 box11986_14_gram30
private theorem box11986_14_gram16_checked : box11986_14_gram16.checkToFrom row11986Orientation.signs (fun _ => false) box11986_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box11986_14_gram16_run box11986_14_gram16_left_eq box11986_14_gram16_right_eq box11986_14_gram17_checked box11986_14_gram30_checked

def box11986_14_gram0 : Tree 12 := .split 9 0x21305187a385a08551737053b07240313270 0 10 (67378316482951) box11986_14_gram1 box11986_14_gram16
private theorem box11986_14_gram0_checked : box11986_14_gram0.checkToFrom row11986Orientation.signs (fun _ => false) box11986_14_start = true :=
  Tree.checkToFrom_split_eq box11986_14_gram0_run box11986_14_gram0_left_eq box11986_14_gram0_right_eq box11986_14_gram1_checked box11986_14_gram16_checked

def box11986_14 : CoherenceTree 12 := .box box11986_14_gram0

theorem box11986_14_checked : box11986_14.withAngles row11986Pattern row11986Orientation.signs row11986Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11986Pattern) (s := row11986Orientation.signs) (cuts := row11986Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box11986_14_gram0)
    box11986_14_start_eq box11986_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
