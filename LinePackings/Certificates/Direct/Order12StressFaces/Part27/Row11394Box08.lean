module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box08.box11394_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box08.box11394_8_gram12

/-! # Gram checks for row 11394 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11394_8_gram0 : Tree 12 := .split 27 0xb4a9a5714031b580a4b9b4a9b084b1838143a172438140312130a4b9b4a9a2b6b2768143b07243813270a4b9b4a9a384a184b372a372 5 11 (-98271832515500) box11394_8_gram1 box11394_8_gram12
private theorem box11394_8_gram0_checked : box11394_8_gram0.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_start = true :=
  Tree.checkToFrom_split_eq box11394_8_gram0_run box11394_8_gram0_left_eq box11394_8_gram0_right_eq box11394_8_gram1_checked box11394_8_gram12_checked

def box11394_8 : CoherenceTree 12 := .box box11394_8_gram0

theorem box11394_8_checked : box11394_8.withAngles row11394Pattern row11394Orientation.signs row11394Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11394Pattern) (s := row11394Orientation.signs) (cuts := row11394Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box11394_8_gram0)
    box11394_8_start_eq box11394_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
