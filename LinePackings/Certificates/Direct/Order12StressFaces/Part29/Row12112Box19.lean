module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.box12112_19_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.box12112_19_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.box12112_19_gram90
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.box12112_19_gram156
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.box12112_19_gram207
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.box12112_19_gram246
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.box12112_19_gram273
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.box12112_19_gram316
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.box12112_19_gram321
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.box12112_19_gram344
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.box12112_19_gram387
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.box12112_19_gram394
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.box12112_19_gram402
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.box12112_19_gram437
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.box12112_19_gram468
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.box12112_19_gram471
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.box12112_19_gram511
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.box12112_19_gram544
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.box12112_19_gram569
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.box12112_19_gram591
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.box12112_19_gram614
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.box12112_19_gram642
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.box12112_19_gram657
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.box12112_19_gram688
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.box12112_19_gram715
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.box12112_19_gram762
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.box12112_19_gram789
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.box12112_19_gram841
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.box12112_19_gram860

/-! # Gram checks for row 12112 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12112_19_gram72 : Tree 12 := .split 0 0x0 2 8 (-161577011761073) box12112_19_gram73 box12112_19_gram90
private theorem box12112_19_gram72_checked : box12112_19_gram72.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram71_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram72_run box12112_19_gram72_left_eq box12112_19_gram72_right_eq box12112_19_gram73_checked box12112_19_gram90_checked

def box12112_19_gram206 : Tree 12 := .split 1 0x2130 3 6 (-6617968113910) box12112_19_gram207 box12112_19_gram246
private theorem box12112_19_gram206_checked : box12112_19_gram206.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram205_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram206_run box12112_19_gram206_left_eq box12112_19_gram206_right_eq box12112_19_gram207_checked box12112_19_gram246_checked

def box12112_19_gram205 : Tree 12 := .split 0 0x0 2 3 (50819758165927) box12112_19_gram206 box12112_19_gram273
private theorem box12112_19_gram205_checked : box12112_19_gram205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram155_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram205_run box12112_19_gram205_left_eq box12112_19_gram205_right_eq box12112_19_gram206_checked box12112_19_gram273_checked

def box12112_19_gram155 : Tree 12 := .split 1 0x6130 2 8 (-161577011761073) box12112_19_gram156 box12112_19_gram205
private theorem box12112_19_gram155_checked : box12112_19_gram155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram71_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram155_run box12112_19_gram155_left_eq box12112_19_gram155_right_eq box12112_19_gram156_checked box12112_19_gram205_checked

def box12112_19_gram71 : Tree 12 := .split 1 0x6032 3 6 (-30406880371882) box12112_19_gram72 box12112_19_gram155
private theorem box12112_19_gram71_checked : box12112_19_gram71.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram70_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram71_run box12112_19_gram71_left_eq box12112_19_gram71_right_eq box12112_19_gram72_checked box12112_19_gram155_checked

def box12112_19_gram70 : Tree 12 := .split 1 0x3280 2 3 (77778195911086) box12112_19_gram71 box12112_19_gram316
private theorem box12112_19_gram70_checked : box12112_19_gram70.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram69_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram70_run box12112_19_gram70_left_eq box12112_19_gram70_right_eq box12112_19_gram71_checked box12112_19_gram316_checked

def box12112_19_gram320 : Tree 12 := .split 0 0x0 2 3 (56097019229900) box12112_19_gram321 box12112_19_gram344
private theorem box12112_19_gram320_checked : box12112_19_gram320.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram319_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram320_run box12112_19_gram320_left_eq box12112_19_gram320_right_eq box12112_19_gram321_checked box12112_19_gram344_checked

def box12112_19_gram319 : Tree 12 := .split 2 0xb2637263 2 8 (-69766550867537) box12112_19_gram320 box12112_19_gram387
private theorem box12112_19_gram319_checked : box12112_19_gram319.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram318_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram319_run box12112_19_gram319_left_eq box12112_19_gram319_right_eq box12112_19_gram320_checked box12112_19_gram387_checked

def box12112_19_gram401 : Tree 12 := .split 2 0x61306032 3 6 (-6617968113910) box12112_19_gram402 box12112_19_gram437
private theorem box12112_19_gram401_checked : box12112_19_gram401.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram393_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram401_run box12112_19_gram401_left_eq box12112_19_gram401_right_eq box12112_19_gram402_checked box12112_19_gram437_checked

def box12112_19_gram393 : Tree 12 := .split 0 0x0 2 3 (56097019229900) box12112_19_gram394 box12112_19_gram401
private theorem box12112_19_gram393_checked : box12112_19_gram393.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram392_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram393_run box12112_19_gram393_left_eq box12112_19_gram393_right_eq box12112_19_gram394_checked box12112_19_gram401_checked

def box12112_19_gram392 : Tree 12 := .split 1 0x6130 2 8 (-69766550867537) box12112_19_gram393 box12112_19_gram468
private theorem box12112_19_gram392_checked : box12112_19_gram392.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram318_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram392_run box12112_19_gram392_left_eq box12112_19_gram392_right_eq box12112_19_gram393_checked box12112_19_gram468_checked

def box12112_19_gram318 : Tree 12 := .split 1 0x6032 3 6 (-30406880371882) box12112_19_gram319 box12112_19_gram392
private theorem box12112_19_gram318_checked : box12112_19_gram318.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram317_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram318_run box12112_19_gram318_left_eq box12112_19_gram318_right_eq box12112_19_gram319_checked box12112_19_gram392_checked

def box12112_19_gram317 : Tree 12 := .split 0 0x0 2 3 (88332718039032) box12112_19_gram318 box12112_19_gram471
private theorem box12112_19_gram317_checked : box12112_19_gram317.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram69_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram317_run box12112_19_gram317_left_eq box12112_19_gram317_right_eq box12112_19_gram318_checked box12112_19_gram471_checked

def box12112_19_gram69 : Tree 12 := .split 0 0x0 2 8 (-115671781314305) box12112_19_gram70 box12112_19_gram317
private theorem box12112_19_gram69_checked : box12112_19_gram69.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram1_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram69_run box12112_19_gram69_left_eq box12112_19_gram69_right_eq box12112_19_gram70_checked box12112_19_gram317_checked

def box12112_19_gram1 : Tree 12 := .split 0 0x0 3 6 (-77984704887826) box12112_19_gram2 box12112_19_gram69
private theorem box12112_19_gram1_checked : box12112_19_gram1.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram0_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram1_run box12112_19_gram1_left_eq box12112_19_gram1_right_eq box12112_19_gram2_checked box12112_19_gram69_checked

def box12112_19_gram543 : Tree 12 := .split 1 0x2130 3 6 (40959856402035) box12112_19_gram544 box12112_19_gram569
private theorem box12112_19_gram543_checked : box12112_19_gram543.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram542_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram543_run box12112_19_gram543_left_eq box12112_19_gram543_right_eq box12112_19_gram544_checked box12112_19_gram569_checked

def box12112_19_gram590 : Tree 12 := .split 6 0x513272835162653261322130 3 6 (40959856402035) box12112_19_gram591 box12112_19_gram614
private theorem box12112_19_gram590_checked : box12112_19_gram590.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram542_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram590_run box12112_19_gram590_left_eq box12112_19_gram590_right_eq box12112_19_gram591_checked box12112_19_gram614_checked

def box12112_19_gram542 : Tree 12 := .split 0 0x0 2 3 (50819758165927) box12112_19_gram543 box12112_19_gram590
private theorem box12112_19_gram542_checked : box12112_19_gram542.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram510_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram542_run box12112_19_gram542_left_eq box12112_19_gram542_right_eq box12112_19_gram543_checked box12112_19_gram590_checked

def box12112_19_gram510 : Tree 12 := .split 2 0x61306032 2 8 (-161577011761073) box12112_19_gram511 box12112_19_gram542
private theorem box12112_19_gram510_checked : box12112_19_gram510.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram509_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram510_run box12112_19_gram510_left_eq box12112_19_gram510_right_eq box12112_19_gram511_checked box12112_19_gram542_checked

def box12112_19_gram641 : Tree 12 := .split 1 0x6130 2 8 (-161577011761073) box12112_19_gram642 box12112_19_gram657
private theorem box12112_19_gram641_checked : box12112_19_gram641.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram509_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram641_run box12112_19_gram641_left_eq box12112_19_gram641_right_eq box12112_19_gram642_checked box12112_19_gram657_checked

def box12112_19_gram509 : Tree 12 := .split 0 0x0 3 6 (64748768660007) box12112_19_gram510 box12112_19_gram641
private theorem box12112_19_gram509_checked : box12112_19_gram509.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram508_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram509_run box12112_19_gram509_left_eq box12112_19_gram509_right_eq box12112_19_gram510_checked box12112_19_gram641_checked

def box12112_19_gram508 : Tree 12 := .split 1 0x3280 2 3 (77778195911086) box12112_19_gram509 box12112_19_gram688
private theorem box12112_19_gram508_checked : box12112_19_gram508.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram507_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram508_run box12112_19_gram508_left_eq box12112_19_gram508_right_eq box12112_19_gram509_checked box12112_19_gram688_checked

def box12112_19_gram714 : Tree 12 := .split 0 0x0 3 6 (64748768660007) box12112_19_gram715 box12112_19_gram762
private theorem box12112_19_gram714_checked : box12112_19_gram714.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram713_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram714_run box12112_19_gram714_left_eq box12112_19_gram714_right_eq box12112_19_gram715_checked box12112_19_gram762_checked

def box12112_19_gram713 : Tree 12 := .split 1 0x4285 2 3 (88502029932276) box12112_19_gram714 box12112_19_gram789
private theorem box12112_19_gram713_checked : box12112_19_gram713.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram507_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram713_run box12112_19_gram713_left_eq box12112_19_gram713_right_eq box12112_19_gram714_checked box12112_19_gram789_checked

def box12112_19_gram507 : Tree 12 := .split 1 0x8673 2 8 (-115671781314305) box12112_19_gram508 box12112_19_gram713
private theorem box12112_19_gram507_checked : box12112_19_gram507.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram506_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram507_run box12112_19_gram507_left_eq box12112_19_gram507_right_eq box12112_19_gram508_checked box12112_19_gram713_checked

def box12112_19_gram840 : Tree 12 := .split 0 0x0 2 8 (-115671781314305) box12112_19_gram841 box12112_19_gram860
private theorem box12112_19_gram840_checked : box12112_19_gram840.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram506_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram840_run box12112_19_gram840_left_eq box12112_19_gram840_right_eq box12112_19_gram841_checked box12112_19_gram860_checked

def box12112_19_gram506 : Tree 12 := .split 0 0x0 3 6 (112326593175952) box12112_19_gram507 box12112_19_gram840
private theorem box12112_19_gram506_checked : box12112_19_gram506.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram0_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram506_run box12112_19_gram506_left_eq box12112_19_gram506_right_eq box12112_19_gram507_checked box12112_19_gram840_checked

def box12112_19_gram0 : Tree 12 := .split 5 0x3210b387b89740316320 3 6 (17170944144063) box12112_19_gram1 box12112_19_gram506
private theorem box12112_19_gram0_checked : box12112_19_gram0.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_start = true :=
  Tree.checkToFrom_split_eq box12112_19_gram0_run box12112_19_gram0_left_eq box12112_19_gram0_right_eq box12112_19_gram1_checked box12112_19_gram506_checked

def box12112_19 : CoherenceTree 12 := .box box12112_19_gram0

theorem box12112_19_checked : box12112_19.withAngles row12112Pattern row12112Orientation.signs row12112Cuts
    (fun _ _ => false) (207297524254374, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12112Pattern) (s := row12112Orientation.signs) (cuts := row12112Cuts)
    (finish := (fun _ _ => false)) (b := (207297524254374, 207482242207841)) (t := box12112_19_gram0)
    box12112_19_start_eq box12112_19_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
