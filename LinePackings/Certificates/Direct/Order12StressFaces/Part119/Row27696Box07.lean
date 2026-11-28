module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box07.box27696_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box07.box27696_7_gram2

/-! # Gram checks for row 27696 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27696_7_gram0 : Tree 12 := .split 10 0x32102130b386a695739561839863856376818531 7 11 (-112712101133979) box27696_7_gram1 box27696_7_gram2
private theorem box27696_7_gram0_checked : box27696_7_gram0.checkToFrom row27696Orientation.signs (fun _ => false) box27696_7_start = true :=
  Tree.checkToFrom_split_eq box27696_7_gram0_run box27696_7_gram0_left_eq box27696_7_gram0_right_eq box27696_7_gram1_checked box27696_7_gram2_checked

def box27696_7 : CoherenceTree 12 := .box box27696_7_gram0

theorem box27696_7_checked : box27696_7.withAngles row27696Pattern row27696Orientation.signs row27696Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27696Pattern) (s := row27696Orientation.signs) (cuts := row27696Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27696_7_gram0)
    box27696_7_start_eq box27696_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
