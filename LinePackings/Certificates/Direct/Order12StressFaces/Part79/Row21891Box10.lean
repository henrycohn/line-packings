module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box10.box21891_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box10.box21891_10_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box10.box21891_10_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box10.box21891_10_gram48

/-! # Gram checks for row 21891 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21891_10_gram11 : Tree 12 := .split 0 0x0 1 2 (84440654735152) box21891_10_gram12 box21891_10_gram31
private theorem box21891_10_gram11_checked : box21891_10_gram11.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box21891_10_gram11_run box21891_10_gram11_left_eq box21891_10_gram11_right_eq box21891_10_gram12_checked box21891_10_gram31_checked

def box21891_10_gram10 : Tree 12 := .split 0 0x0 2 4 (-65514507941669) box21891_10_gram11 box21891_10_gram48
private theorem box21891_10_gram10_checked : box21891_10_gram10.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box21891_10_gram10_run box21891_10_gram10_left_eq box21891_10_gram10_right_eq box21891_10_gram11_checked box21891_10_gram48_checked

def box21891_10_gram0 : Tree 12 := .split 9 0x50212130321095a621535371437185312130 2 4 (-106623297019088) box21891_10_gram1 box21891_10_gram10
private theorem box21891_10_gram0_checked : box21891_10_gram0.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_start = true :=
  Tree.checkToFrom_split_eq box21891_10_gram0_run box21891_10_gram0_left_eq box21891_10_gram0_right_eq box21891_10_gram1_checked box21891_10_gram10_checked

def box21891_10 : CoherenceTree 12 := .box box21891_10_gram0

theorem box21891_10_checked : box21891_10.withAngles row21891Pattern row21891Orientation.signs row21891Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21891Pattern) (s := row21891Orientation.signs) (cuts := row21891Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box21891_10_gram0)
    box21891_10_start_eq box21891_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
