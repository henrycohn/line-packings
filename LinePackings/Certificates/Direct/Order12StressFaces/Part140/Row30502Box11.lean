module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box11.box30502_11_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box11.box30502_11_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box11.box30502_11_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box11.box30502_11_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box11.box30502_11_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box11.box30502_11_gram38

/-! # Gram checks for row 30502 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30502_11_gram13 : Tree 12 := .split 5 0x91757120216060522150 2 3 (91592069920696) box30502_11_gram14 box30502_11_gram25
private theorem box30502_11_gram13_checked : box30502_11_gram13.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box30502_11_gram13_run box30502_11_gram13_left_eq box30502_11_gram13_right_eq box30502_11_gram14_checked box30502_11_gram25_checked

def box30502_11_gram9 : Tree 12 := .split 1 0x7032 0 5 (169750631066612) box30502_11_gram10 box30502_11_gram13
private theorem box30502_11_gram9_checked : box30502_11_gram9.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box30502_11_gram9_run box30502_11_gram9_left_eq box30502_11_gram9_right_eq box30502_11_gram10_checked box30502_11_gram13_checked

def box30502_11_gram7 : Tree 12 := .split 0 0x0 2 3 (69560036748830) box30502_11_gram8 box30502_11_gram9
private theorem box30502_11_gram7_checked : box30502_11_gram7.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box30502_11_gram7_run box30502_11_gram7_left_eq box30502_11_gram7_right_eq box30502_11_gram8_checked box30502_11_gram9_checked

def box30502_11_gram1 : Tree 12 := .split 0 0x0 0 5 (131280148111517) box30502_11_gram2 box30502_11_gram7
private theorem box30502_11_gram1_checked : box30502_11_gram1.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box30502_11_gram1_run box30502_11_gram1_left_eq box30502_11_gram1_right_eq box30502_11_gram2_checked box30502_11_gram7_checked

def box30502_11_gram0 : Tree 12 := .split 2 0x7692b682 2 3 (113624103092562) box30502_11_gram1 box30502_11_gram38
private theorem box30502_11_gram0_checked : box30502_11_gram0.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_start = true :=
  Tree.checkToFrom_split_eq box30502_11_gram0_run box30502_11_gram0_left_eq box30502_11_gram0_right_eq box30502_11_gram1_checked box30502_11_gram38_checked

def box30502_11 : CoherenceTree 12 := .box box30502_11_gram0

theorem box30502_11_checked : box30502_11.withAngles row30502Pattern row30502Orientation.signs row30502Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30502Pattern) (s := row30502Orientation.signs) (cuts := row30502Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box30502_11_gram0)
    box30502_11_start_eq box30502_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
