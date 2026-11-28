module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Box12.box5148_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Box12.box5148_12_gram8

/-! # Gram checks for row 5148 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5148_12_gram0 : Tree 12 := .split 13 0x213032614031213032104381326121303210a483a18332612130 2 10 (117589355706549) box5148_12_gram1 box5148_12_gram8
private theorem box5148_12_gram0_checked : box5148_12_gram0.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_start = true :=
  Tree.checkToFrom_split_eq box5148_12_gram0_run box5148_12_gram0_left_eq box5148_12_gram0_right_eq box5148_12_gram1_checked box5148_12_gram8_checked

def box5148_12 : CoherenceTree 12 := .box box5148_12_gram0

theorem box5148_12_checked : box5148_12.withAngles row5148Pattern row5148Orientation.signs row5148Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5148Pattern) (s := row5148Orientation.signs) (cuts := row5148Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box5148_12_gram0)
    box5148_12_start_eq box5148_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
