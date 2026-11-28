module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Box07.box17457_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Box07.box17457_7_gram2

/-! # Gram checks for row 17457 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17457_7_gram0 : Tree 12 := .split 4 0x2130b28791433280 3 5 (-113944985933378) box17457_7_gram1 box17457_7_gram2
private theorem box17457_7_gram0_checked : box17457_7_gram0.checkToFrom row17457Orientation.signs (fun _ => false) box17457_7_start = true :=
  Tree.checkToFrom_split_eq box17457_7_gram0_run box17457_7_gram0_left_eq box17457_7_gram0_right_eq box17457_7_gram1_checked box17457_7_gram2_checked

def box17457_7 : CoherenceTree 12 := .box box17457_7_gram0

theorem box17457_7_checked : box17457_7.withAngles row17457Pattern row17457Orientation.signs row17457Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17457Pattern) (s := row17457Orientation.signs) (cuts := row17457Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box17457_7_gram0)
    box17457_7_start_eq box17457_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
