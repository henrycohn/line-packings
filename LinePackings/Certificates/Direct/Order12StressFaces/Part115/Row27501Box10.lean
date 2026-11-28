module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27501Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27501Box10.box27501_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27501Box10.box27501_10_gram4

/-! # Gram checks for row 27501 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27501_10_gram0 : Tree 12 := .split 37 0xb16563946094652196506350435032102165609482b15061b351652160215021965021656094652160219650631054ba71b573956095b3759275b265b1652165a4816051652150212150 1 7 (-128478980926250) box27501_10_gram1 box27501_10_gram4
private theorem box27501_10_gram0_checked : box27501_10_gram0.checkToFrom row27501Orientation.signs (fun _ => false) box27501_10_start = true :=
  Tree.checkToFrom_split_eq box27501_10_gram0_run box27501_10_gram0_left_eq box27501_10_gram0_right_eq box27501_10_gram1_checked box27501_10_gram4_checked

def box27501_10 : CoherenceTree 12 := .box box27501_10_gram0

theorem box27501_10_checked : box27501_10.withAngles row27501Pattern row27501Orientation.signs row27501Cuts
    (fun _ _ => false) (207482242207841, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27501Pattern) (s := row27501Orientation.signs) (cuts := row27501Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 208221114021707)) (t := box27501_10_gram0)
    box27501_10_start_eq box27501_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
