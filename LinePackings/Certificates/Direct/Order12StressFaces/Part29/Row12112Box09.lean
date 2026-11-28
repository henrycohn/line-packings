module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.box12112_9_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.box12112_9_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.box12112_9_gram118
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.box12112_9_gram152
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.box12112_9_gram185
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.box12112_9_gram216
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.box12112_9_gram219
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.box12112_9_gram268
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.box12112_9_gram305
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.box12112_9_gram339
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.box12112_9_gram363
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.box12112_9_gram380
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.box12112_9_gram403
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.box12112_9_gram434
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.box12112_9_gram472
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.box12112_9_gram511
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.box12112_9_gram538

/-! # Gram checks for row 12112 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12112_9_gram151 : Tree 12 := .split 0 0x0 2 3 (48014432735374) box12112_9_gram152 box12112_9_gram185
private theorem box12112_9_gram151_checked : box12112_9_gram151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram117_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram151_run box12112_9_gram151_left_eq box12112_9_gram151_right_eq box12112_9_gram152_checked box12112_9_gram185_checked

def box12112_9_gram117 : Tree 12 := .split 1 0x6130 2 8 (-158837298165004) box12112_9_gram118 box12112_9_gram151
private theorem box12112_9_gram117_checked : box12112_9_gram117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram59_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram117_run box12112_9_gram117_left_eq box12112_9_gram117_right_eq box12112_9_gram118_checked box12112_9_gram151_checked

def box12112_9_gram59 : Tree 12 := .split 1 0x6032 3 6 (-35074535097991) box12112_9_gram60 box12112_9_gram117
private theorem box12112_9_gram59_checked : box12112_9_gram59.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram58_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram59_run box12112_9_gram59_left_eq box12112_9_gram59_right_eq box12112_9_gram60_checked box12112_9_gram117_checked

def box12112_9_gram58 : Tree 12 := .split 1 0x3280 2 3 (77584860830264) box12112_9_gram59 box12112_9_gram216
private theorem box12112_9_gram58_checked : box12112_9_gram58.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram57_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram58_run box12112_9_gram58_left_eq box12112_9_gram58_right_eq box12112_9_gram59_checked box12112_9_gram216_checked

def box12112_9_gram218 : Tree 12 := .split 1 0x6032 3 6 (-35074535097991) box12112_9_gram219 box12112_9_gram268
private theorem box12112_9_gram218_checked : box12112_9_gram218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram217_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram218_run box12112_9_gram218_left_eq box12112_9_gram218_right_eq box12112_9_gram219_checked box12112_9_gram268_checked

def box12112_9_gram217 : Tree 12 := .split 0 0x0 2 3 (84269126462533) box12112_9_gram218 box12112_9_gram305
private theorem box12112_9_gram217_checked : box12112_9_gram217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram57_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram217_run box12112_9_gram217_left_eq box12112_9_gram217_right_eq box12112_9_gram218_checked box12112_9_gram305_checked

def box12112_9_gram57 : Tree 12 := .split 0 0x0 2 8 (-112039533656831) box12112_9_gram58 box12112_9_gram217
private theorem box12112_9_gram57_checked : box12112_9_gram57.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram57_run box12112_9_gram57_left_eq box12112_9_gram57_right_eq box12112_9_gram58_checked box12112_9_gram217_checked

def box12112_9_gram1 : Tree 12 := .split 0 0x0 3 6 (-83216454652224) box12112_9_gram2 box12112_9_gram57
private theorem box12112_9_gram1_checked : box12112_9_gram1.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram1_run box12112_9_gram1_left_eq box12112_9_gram1_right_eq box12112_9_gram2_checked box12112_9_gram57_checked

def box12112_9_gram362 : Tree 12 := .split 0 0x0 2 3 (48014432735374) box12112_9_gram363 box12112_9_gram380
private theorem box12112_9_gram362_checked : box12112_9_gram362.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram338_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram362_run box12112_9_gram362_left_eq box12112_9_gram362_right_eq box12112_9_gram363_checked box12112_9_gram380_checked

def box12112_9_gram338 : Tree 12 := .split 2 0x61306032 2 8 (-158837298165004) box12112_9_gram339 box12112_9_gram362
private theorem box12112_9_gram338_checked : box12112_9_gram338.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram337_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram338_run box12112_9_gram338_left_eq box12112_9_gram338_right_eq box12112_9_gram339_checked box12112_9_gram362_checked

def box12112_9_gram337 : Tree 12 := .split 0 0x0 3 6 (61209304010476) box12112_9_gram338 box12112_9_gram403
private theorem box12112_9_gram337_checked : box12112_9_gram337.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram336_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram337_run box12112_9_gram337_left_eq box12112_9_gram337_right_eq box12112_9_gram338_checked box12112_9_gram403_checked

def box12112_9_gram336 : Tree 12 := .split 1 0x3280 2 3 (77584860830264) box12112_9_gram337 box12112_9_gram434
private theorem box12112_9_gram336_checked : box12112_9_gram336.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram335_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram336_run box12112_9_gram336_left_eq box12112_9_gram336_right_eq box12112_9_gram337_checked box12112_9_gram434_checked

def box12112_9_gram471 : Tree 12 := .split 0 0x0 2 3 (84436012466180) box12112_9_gram472 box12112_9_gram511
private theorem box12112_9_gram471_checked : box12112_9_gram471.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram335_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram471_run box12112_9_gram471_left_eq box12112_9_gram471_right_eq box12112_9_gram472_checked box12112_9_gram511_checked

def box12112_9_gram335 : Tree 12 := .split 0 0x0 2 8 (-112039533656831) box12112_9_gram336 box12112_9_gram471
private theorem box12112_9_gram335_checked : box12112_9_gram335.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram334_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram335_run box12112_9_gram335_left_eq box12112_9_gram335_right_eq box12112_9_gram336_checked box12112_9_gram471_checked

def box12112_9_gram334 : Tree 12 := .split 0 0x0 3 6 (109351223564710) box12112_9_gram335 box12112_9_gram538
private theorem box12112_9_gram334_checked : box12112_9_gram334.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram334_run box12112_9_gram334_left_eq box12112_9_gram334_right_eq box12112_9_gram335_checked box12112_9_gram538_checked

def box12112_9_gram0 : Tree 12 := .split 3 0xb38740316320 3 6 (13067384456243) box12112_9_gram1 box12112_9_gram334
private theorem box12112_9_gram0_checked : box12112_9_gram0.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_start = true :=
  Tree.checkToFrom_split_eq box12112_9_gram0_run box12112_9_gram0_left_eq box12112_9_gram0_right_eq box12112_9_gram1_checked box12112_9_gram334_checked

def box12112_9 : CoherenceTree 12 := .box box12112_9_gram0

theorem box12112_9_checked : box12112_9.withAngles row12112Pattern row12112Orientation.signs row12112Cuts
    (fun _ _ => false) (205450344719711, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12112Pattern) (s := row12112Orientation.signs) (cuts := row12112Cuts)
    (finish := (fun _ _ => false)) (b := (205450344719711, 205635062673177)) (t := box12112_9_gram0)
    box12112_9_start_eq box12112_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
