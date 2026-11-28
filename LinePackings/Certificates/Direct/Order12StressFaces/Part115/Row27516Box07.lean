module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box07.box27516_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box07.box27516_7_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box07.box27516_7_gram60

/-! # Gram checks for row 27516 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27516_7_gram20 : Tree 12 := .split 0 0x0 1 9 (128729686645062) box27516_7_gram21 box27516_7_gram60
private theorem box27516_7_gram20_checked : box27516_7_gram20.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27516_7_gram20_run box27516_7_gram20_left_eq box27516_7_gram20_right_eq box27516_7_gram21_checked box27516_7_gram60_checked

def box27516_7_gram0 : Tree 12 := .split 2 0x9184ba53 5 9 (-104095918997008) box27516_7_gram1 box27516_7_gram20
private theorem box27516_7_gram0_checked : box27516_7_gram0.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_start = true :=
  Tree.checkToFrom_split_eq box27516_7_gram0_run box27516_7_gram0_left_eq box27516_7_gram0_right_eq box27516_7_gram1_checked box27516_7_gram20_checked

def box27516_7 : CoherenceTree 12 := .box box27516_7_gram0

theorem box27516_7_checked : box27516_7.withAngles row27516Pattern row27516Orientation.signs row27516Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27516Pattern) (s := row27516Orientation.signs) (cuts := row27516Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27516_7_gram0)
    box27516_7_start_eq box27516_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
