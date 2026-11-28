module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box12.box12898_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box12.box12898_12_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box12.box12898_12_gram92

/-! # Gram checks for row 12898 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12898_12_gram1 : Tree 12 := .split 0 0x0 7 8 (117166467163331) box12898_12_gram2 box12898_12_gram35
private theorem box12898_12_gram1_checked : box12898_12_gram1.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box12898_12_gram1_run box12898_12_gram1_left_eq box12898_12_gram1_right_eq box12898_12_gram2_checked box12898_12_gram35_checked

def box12898_12_gram0 : Tree 12 := .split 10 0x60323260213060323260a9426032b295a2637263 6 7 (117589355706549) box12898_12_gram1 box12898_12_gram92
private theorem box12898_12_gram0_checked : box12898_12_gram0.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_start = true :=
  Tree.checkToFrom_split_eq box12898_12_gram0_run box12898_12_gram0_left_eq box12898_12_gram0_right_eq box12898_12_gram1_checked box12898_12_gram92_checked

def box12898_12 : CoherenceTree 12 := .box box12898_12_gram0

theorem box12898_12_checked : box12898_12.withAngles row12898Pattern row12898Orientation.signs row12898Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12898Pattern) (s := row12898Orientation.signs) (cuts := row12898Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box12898_12_gram0)
    box12898_12_start_eq box12898_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
