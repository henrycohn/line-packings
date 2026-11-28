module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box11.box12898_11_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box11.box12898_11_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box11.box12898_11_gram88

/-! # Gram checks for row 12898 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12898_11_gram1 : Tree 12 := .split 0 0x0 7 8 (117116582792476) box12898_11_gram2 box12898_11_gram33
private theorem box12898_11_gram1_checked : box12898_11_gram1.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box12898_11_gram1_run box12898_11_gram1_left_eq box12898_11_gram1_right_eq box12898_11_gram2_checked box12898_11_gram33_checked

def box12898_11_gram0 : Tree 12 := .split 9 0x21306032326060323260a942b295a2637263 6 7 (116858542213402) box12898_11_gram1 box12898_11_gram88
private theorem box12898_11_gram0_checked : box12898_11_gram0.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_start = true :=
  Tree.checkToFrom_split_eq box12898_11_gram0_run box12898_11_gram0_left_eq box12898_11_gram0_right_eq box12898_11_gram1_checked box12898_11_gram88_checked

def box12898_11 : CoherenceTree 12 := .box box12898_11_gram0

theorem box12898_11_checked : box12898_11.withAngles row12898Pattern row12898Orientation.signs row12898Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12898Pattern) (s := row12898Orientation.signs) (cuts := row12898Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box12898_11_gram0)
    box12898_11_start_eq box12898_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
