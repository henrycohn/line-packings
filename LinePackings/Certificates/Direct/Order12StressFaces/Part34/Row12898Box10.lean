module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box10.box12898_10_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box10.box12898_10_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box10.box12898_10_gram74

/-! # Gram checks for row 12898 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12898_10_gram1 : Tree 12 := .split 0 0x0 7 8 (117061413710058) box12898_10_gram2 box12898_10_gram27
private theorem box12898_10_gram1_checked : box12898_10_gram1.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box12898_10_gram1_run box12898_10_gram1_left_eq box12898_10_gram1_right_eq box12898_10_gram2_checked box12898_10_gram27_checked

def box12898_10_gram0 : Tree 12 := .split 9 0x21303260603232606032a942b295a2637263 6 7 (116128698489512) box12898_10_gram1 box12898_10_gram74
private theorem box12898_10_gram0_checked : box12898_10_gram0.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_start = true :=
  Tree.checkToFrom_split_eq box12898_10_gram0_run box12898_10_gram0_left_eq box12898_10_gram0_right_eq box12898_10_gram1_checked box12898_10_gram74_checked

def box12898_10 : CoherenceTree 12 := .box box12898_10_gram0

theorem box12898_10_checked : box12898_10.withAngles row12898Pattern row12898Orientation.signs row12898Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12898Pattern) (s := row12898Orientation.signs) (cuts := row12898Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box12898_10_gram0)
    box12898_10_start_eq box12898_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
