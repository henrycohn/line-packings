module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box08.box12077_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box08.box12077_8_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box08.box12077_8_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box08.box12077_8_gram70

/-! # Gram checks for row 12077 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12077_8_gram19 : Tree 12 := .split 0 0x0 8 10 (-68451477373796) box12077_8_gram20 box12077_8_gram45
private theorem box12077_8_gram19_checked : box12077_8_gram19.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box12077_8_gram19_run box12077_8_gram19_left_eq box12077_8_gram19_right_eq box12077_8_gram20_checked box12077_8_gram45_checked

def box12077_8_gram18 : Tree 12 := .split 0 0x0 10 11 (-114671920349500) box12077_8_gram19 box12077_8_gram70
private theorem box12077_8_gram18_checked : box12077_8_gram18.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box12077_8_gram18_run box12077_8_gram18_left_eq box12077_8_gram18_right_eq box12077_8_gram19_checked box12077_8_gram70_checked

def box12077_8_gram0 : Tree 12 := .split 15 0x21303260613060323260603293b853b8b598b396429682957263b0636592 8 10 (-114671920349500) box12077_8_gram1 box12077_8_gram18
private theorem box12077_8_gram0_checked : box12077_8_gram0.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_start = true :=
  Tree.checkToFrom_split_eq box12077_8_gram0_run box12077_8_gram0_left_eq box12077_8_gram0_right_eq box12077_8_gram1_checked box12077_8_gram18_checked

def box12077_8 : CoherenceTree 12 := .box box12077_8_gram0

theorem box12077_8_checked : box12077_8.withAngles row12077Pattern row12077Orientation.signs row12077Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12077Pattern) (s := row12077Orientation.signs) (cuts := row12077Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box12077_8_gram0)
    box12077_8_start_eq box12077_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
