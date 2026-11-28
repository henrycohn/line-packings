module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box10.box30502_10_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box10.box30502_10_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box10.box30502_10_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box10.box30502_10_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box10.box30502_10_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box10.box30502_10_gram28

/-! # Gram checks for row 30502 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30502_10_gram11 : Tree 12 := .split 5 0x91757120216060522150 2 3 (91244018958479) box30502_10_gram12 box30502_10_gram19
private theorem box30502_10_gram11_checked : box30502_10_gram11.checkToFrom row30502Orientation.signs (fun _ => false) box30502_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box30502_10_gram11_run box30502_10_gram11_left_eq box30502_10_gram11_right_eq box30502_10_gram12_checked box30502_10_gram19_checked

def box30502_10_gram9 : Tree 12 := .split 1 0x7032 0 5 (169246462665178) box30502_10_gram10 box30502_10_gram11
private theorem box30502_10_gram9_checked : box30502_10_gram9.checkToFrom row30502Orientation.signs (fun _ => false) box30502_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box30502_10_gram9_run box30502_10_gram9_left_eq box30502_10_gram9_right_eq box30502_10_gram10_checked box30502_10_gram11_checked

def box30502_10_gram7 : Tree 12 := .split 0 0x0 2 3 (68964585593736) box30502_10_gram8 box30502_10_gram9
private theorem box30502_10_gram7_checked : box30502_10_gram7.checkToFrom row30502Orientation.signs (fun _ => false) box30502_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box30502_10_gram7_run box30502_10_gram7_left_eq box30502_10_gram7_right_eq box30502_10_gram8_checked box30502_10_gram9_checked

def box30502_10_gram1 : Tree 12 := .split 0 0x0 0 5 (130641247215582) box30502_10_gram2 box30502_10_gram7
private theorem box30502_10_gram1_checked : box30502_10_gram1.checkToFrom row30502Orientation.signs (fun _ => false) box30502_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box30502_10_gram1_run box30502_10_gram1_left_eq box30502_10_gram1_right_eq box30502_10_gram2_checked box30502_10_gram7_checked

def box30502_10_gram0 : Tree 12 := .split 6 0x927676929276329750612160 2 3 (113523452323222) box30502_10_gram1 box30502_10_gram28
private theorem box30502_10_gram0_checked : box30502_10_gram0.checkToFrom row30502Orientation.signs (fun _ => false) box30502_10_start = true :=
  Tree.checkToFrom_split_eq box30502_10_gram0_run box30502_10_gram0_left_eq box30502_10_gram0_right_eq box30502_10_gram1_checked box30502_10_gram28_checked

def box30502_10 : CoherenceTree 12 := .box box30502_10_gram0

theorem box30502_10_checked : box30502_10.withAngles row30502Pattern row30502Orientation.signs row30502Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30502Pattern) (s := row30502Orientation.signs) (cuts := row30502Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box30502_10_gram0)
    box30502_10_start_eq box30502_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
