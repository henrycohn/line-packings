module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box11.box12266_11_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box11.box12266_11_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box11.box12266_11_gram72

/-! # Gram checks for row 12266 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12266_11_gram1 : Tree 12 := .split 0 0x0 4 6 (-116858542213403) box12266_11_gram2 box12266_11_gram57
private theorem box12266_11_gram1_checked : box12266_11_gram1.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box12266_11_gram1_run box12266_11_gram1_left_eq box12266_11_gram1_right_eq box12266_11_gram2_checked box12266_11_gram57_checked

def box12266_11_gram0 : Tree 12 := .split 9 0x2130321021303210213032106397a7b22130 3 4 (116858542213402) box12266_11_gram1 box12266_11_gram72
private theorem box12266_11_gram0_checked : box12266_11_gram0.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_start = true :=
  Tree.checkToFrom_split_eq box12266_11_gram0_run box12266_11_gram0_left_eq box12266_11_gram0_right_eq box12266_11_gram1_checked box12266_11_gram72_checked

def box12266_11 : CoherenceTree 12 := .box box12266_11_gram0

theorem box12266_11_checked : box12266_11.withAngles row12266Pattern row12266Orientation.signs row12266Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12266Pattern) (s := row12266Orientation.signs) (cuts := row12266Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box12266_11_gram0)
    box12266_11_start_eq box12266_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
