module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box11.box30664_11_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box11.box30664_11_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box11.box30664_11_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box11.box30664_11_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box11.box30664_11_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box11.box30664_11_gram40

/-! # Gram checks for row 30664 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30664_11_gram5 : Tree 12 := .split 2 0x97b6b596 6 7 (96485009565133) box30664_11_gram6 box30664_11_gram23
private theorem box30664_11_gram5_checked : box30664_11_gram5.checkToFrom row30664Orientation.signs (fun _ => false) box30664_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box30664_11_gram5_run box30664_11_gram5_left_eq box30664_11_gram5_right_eq box30664_11_gram6_checked box30664_11_gram23_checked

def box30664_11_gram4 : Tree 12 := .split 1 0xb276 9 11 (-170355623446205) box30664_11_gram5 box30664_11_gram34
private theorem box30664_11_gram4_checked : box30664_11_gram4.checkToFrom row30664Orientation.signs (fun _ => false) box30664_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box30664_11_gram4_run box30664_11_gram4_left_eq box30664_11_gram4_right_eq box30664_11_gram5_checked box30664_11_gram34_checked

def box30664_11_gram2 : Tree 12 := .split 0 0x0 6 7 (73916127129659) box30664_11_gram3 box30664_11_gram4
private theorem box30664_11_gram2_checked : box30664_11_gram2.checkToFrom row30664Orientation.signs (fun _ => false) box30664_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box30664_11_gram2_run box30664_11_gram2_left_eq box30664_11_gram2_right_eq box30664_11_gram3_checked box30664_11_gram4_checked

def box30664_11_gram1 : Tree 12 := .split 0 0x0 9 11 (-131381825149904) box30664_11_gram2 box30664_11_gram39
private theorem box30664_11_gram1_checked : box30664_11_gram1.checkToFrom row30664Orientation.signs (fun _ => false) box30664_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box30664_11_gram1_run box30664_11_gram1_left_eq box30664_11_gram1_right_eq box30664_11_gram2_checked box30664_11_gram39_checked

def box30664_11_gram0 : Tree 12 := .split 4 0xb9a67042a6b853a8 6 7 (119053892000608) box30664_11_gram1 box30664_11_gram40
private theorem box30664_11_gram0_checked : box30664_11_gram0.checkToFrom row30664Orientation.signs (fun _ => false) box30664_11_start = true :=
  Tree.checkToFrom_split_eq box30664_11_gram0_run box30664_11_gram0_left_eq box30664_11_gram0_right_eq box30664_11_gram1_checked box30664_11_gram40_checked

def box30664_11 : CoherenceTree 12 := .box box30664_11_gram0

theorem box30664_11_checked : box30664_11.withAngles row30664Pattern row30664Orientation.signs row30664Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30664Pattern) (s := row30664Orientation.signs) (cuts := row30664Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box30664_11_gram0)
    box30664_11_start_eq box30664_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
