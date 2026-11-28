module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box11.box27029_11_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box11.box27029_11_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box11.box27029_11_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box11.box27029_11_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box11.box27029_11_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box11.box27029_11_gram62
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box11.box27029_11_gram69
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box11.box27029_11_gram88

/-! # Gram checks for row 27029 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27029_11_gram17 : Tree 12 := .split 1 0xb051 3 11 (-61556675618417) box27029_11_gram18 box27029_11_gram39
private theorem box27029_11_gram17_checked : box27029_11_gram17.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box27029_11_gram17_run box27029_11_gram17_left_eq box27029_11_gram17_right_eq box27029_11_gram18_checked box27029_11_gram39_checked

def box27029_11_gram11 : Tree 12 := .split 0 0x0 1 11 (81733044905104) box27029_11_gram12 box27029_11_gram17
private theorem box27029_11_gram11_checked : box27029_11_gram11.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box27029_11_gram11_run box27029_11_gram11_left_eq box27029_11_gram11_right_eq box27029_11_gram12_checked box27029_11_gram17_checked

def box27029_11_gram1 : Tree 12 := .split 1 0xa1b5 3 11 (-97617380831736) box27029_11_gram2 box27029_11_gram11
private theorem box27029_11_gram1_checked : box27029_11_gram1.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27029_11_gram1_run box27029_11_gram1_left_eq box27029_11_gram1_right_eq box27029_11_gram2_checked box27029_11_gram11_checked

def box27029_11_gram61 : Tree 12 := .split 3 0xa17571b5b051 3 11 (-50601354251828) box27029_11_gram62 box27029_11_gram69
private theorem box27029_11_gram61_checked : box27029_11_gram61.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram60_left = true :=
  Tree.checkToFrom_split_eq box27029_11_gram61_run box27029_11_gram61_left_eq box27029_11_gram61_right_eq box27029_11_gram62_checked box27029_11_gram69_checked

def box27029_11_gram60 : Tree 12 := .split 0 0x0 1 11 (166058424316172) box27029_11_gram61 box27029_11_gram88
private theorem box27029_11_gram60_checked : box27029_11_gram60.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram58_right = true :=
  Tree.checkToFrom_split_eq box27029_11_gram60_run box27029_11_gram60_left_eq box27029_11_gram60_right_eq box27029_11_gram61_checked box27029_11_gram88_checked

def box27029_11_gram58 : Tree 12 := .split 3 0x61b5b781b351 3 11 (-75706738098558) box27029_11_gram59 box27029_11_gram60
private theorem box27029_11_gram58_checked : box27029_11_gram58.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27029_11_gram58_run box27029_11_gram58_left_eq box27029_11_gram58_right_eq box27029_11_gram59_checked box27029_11_gram60_checked

def box27029_11_gram0 : Tree 12 := .split 10 0x5410502121503210a0515021a3b5b35270528271 1 11 (123895734610638) box27029_11_gram1 box27029_11_gram58
private theorem box27029_11_gram0_checked : box27029_11_gram0.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_start = true :=
  Tree.checkToFrom_split_eq box27029_11_gram0_run box27029_11_gram0_left_eq box27029_11_gram0_right_eq box27029_11_gram1_checked box27029_11_gram58_checked

def box27029_11 : CoherenceTree 12 := .box box27029_11_gram0

theorem box27029_11_checked : box27029_11.withAngles row27029Pattern row27029Orientation.signs row27029Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27029Pattern) (s := row27029Orientation.signs) (cuts := row27029Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27029_11_gram0)
    box27029_11_start_eq box27029_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
