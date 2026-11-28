module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box09.box12077_9_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box09.box12077_9_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box09.box12077_9_gram70

/-! # Gram checks for row 12077 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12077_9_gram1 : Tree 12 := .split 1 0xa3b7 8 10 (-114872357371954) box12077_9_gram2 box12077_9_gram19
private theorem box12077_9_gram1_checked : box12077_9_gram1.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box12077_9_gram1_run box12077_9_gram1_left_eq box12077_9_gram1_right_eq box12077_9_gram2_checked box12077_9_gram19_checked

def box12077_9_gram0 : Tree 12 := .split 17 0x21303260613060324031326093b853b8b5984296a8958295b0837263659260324371 10 11 (-115399824534878) box12077_9_gram1 box12077_9_gram70
private theorem box12077_9_gram0_checked : box12077_9_gram0.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_start = true :=
  Tree.checkToFrom_split_eq box12077_9_gram0_run box12077_9_gram0_left_eq box12077_9_gram0_right_eq box12077_9_gram1_checked box12077_9_gram70_checked

def box12077_9 : CoherenceTree 12 := .box box12077_9_gram0

theorem box12077_9_checked : box12077_9.withAngles row12077Pattern row12077Orientation.signs row12077Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12077Pattern) (s := row12077Orientation.signs) (cuts := row12077Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box12077_9_gram0)
    box12077_9_start_eq box12077_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
