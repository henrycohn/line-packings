module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box12.box29713_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box12.box29713_12_gram32

/-! # Gram checks for row 29713 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29713_12_gram0 : Tree 12 := .split 5 0xb0a7a8645263b891a470 1 10 (115751212583107) box29713_12_gram1 box29713_12_gram32
private theorem box29713_12_gram0_checked : box29713_12_gram0.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_start = true :=
  Tree.checkToFrom_split_eq box29713_12_gram0_run box29713_12_gram0_left_eq box29713_12_gram0_right_eq box29713_12_gram1_checked box29713_12_gram32_checked

def box29713_12 : CoherenceTree 12 := .box box29713_12_gram0

theorem box29713_12_checked : box29713_12.withAngles row29713Pattern row29713Orientation.signs row29713Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29713Pattern) (s := row29713Orientation.signs) (cuts := row29713Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box29713_12_gram0)
    box29713_12_start_eq box29713_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
