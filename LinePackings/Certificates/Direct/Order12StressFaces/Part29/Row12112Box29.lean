module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram79
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram98
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram121
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram152
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram157
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram180
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram194
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram195
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram200
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram212
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram225
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram238
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram249
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram277
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram312
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram331
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram380
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram386
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram409
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram434
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram491
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram508
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram532
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram586
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram619
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram634
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram643
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram685
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram699
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram726
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram742
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram767
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram781
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram814
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram852
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram860
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram876
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram911
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram924
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram965
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram975
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram1024
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram1063
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram1070
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram1074
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram1101
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram1116
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram1121
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram1181
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.box12112_29_gram1204

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12112_29_gram120 : Tree 12 := .split 0 0x0 2 3 (41425312911852) box12112_29_gram121 box12112_29_gram152
private theorem box12112_29_gram120_checked : box12112_29_gram120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram119_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram120_run box12112_29_gram120_left_eq box12112_29_gram120_right_eq box12112_29_gram121_checked box12112_29_gram152_checked

def box12112_29_gram119 : Tree 12 := .split 6 0x726351635162653261326130 2 8 (-139641015824701) box12112_29_gram120 box12112_29_gram157
private theorem box12112_29_gram119_checked : box12112_29_gram119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram97_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram119_run box12112_29_gram119_left_eq box12112_29_gram119_right_eq box12112_29_gram120_checked box12112_29_gram157_checked

def box12112_29_gram97 : Tree 12 := .split 2 0x60322130 3 6 (-49098877097051) box12112_29_gram98 box12112_29_gram119
private theorem box12112_29_gram97_checked : box12112_29_gram97.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram96_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram97_run box12112_29_gram97_left_eq box12112_29_gram97_right_eq box12112_29_gram98_checked box12112_29_gram119_checked

def box12112_29_gram96 : Tree 12 := .split 0 0x0 2 3 (53523501159865) box12112_29_gram97 box12112_29_gram180
private theorem box12112_29_gram96_checked : box12112_29_gram96.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram78_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram96_run box12112_29_gram96_left_eq box12112_29_gram96_right_eq box12112_29_gram97_checked box12112_29_gram180_checked

def box12112_29_gram78 : Tree 12 := .split 0 0x0 2 8 (-159953758446228) box12112_29_gram79 box12112_29_gram96
private theorem box12112_29_gram78_checked : box12112_29_gram78.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram77_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram78_run box12112_29_gram78_left_eq box12112_29_gram78_right_eq box12112_29_gram79_checked box12112_29_gram96_checked

def box12112_29_gram193 : Tree 12 := .split 166 0x6197b387917672857283b8738273b2635082b372506276326532803270326032758032806197b38772857283b87382735082b3725062653271326132803270326032758032802130b387917672857283b8738273b2635082b372506276326532803270327580328072857283827350825062653280327032603275803280b38772857283b8738273b263a7b25082b37250626532613280327032603275803280b38772857283b8738273b2635082b37250626532803270327580328072857283827350825062653280327032603275803280728572838273508271328032703275803280728572838273b2635082506265328032703260327580328072857283827350828032703275803280b38772857283b87382735082b37291725062653280327032603275803280213092867285728386738273b2635082b37250628632653280327032603275803280 3 6 (-13858654528021) box12112_29_gram194 box12112_29_gram195
private theorem box12112_29_gram193_checked : box12112_29_gram193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram192_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram193_run box12112_29_gram193_left_eq box12112_29_gram193_right_eq box12112_29_gram194_checked box12112_29_gram195_checked

def box12112_29_gram192 : Tree 12 := .split 60 0x728572838273508280327032758032807285728382735082803270327580328072857283827350828032703275803280728572838273b17350827532803270323280b3877285728382735062b832753265328032328080323280728382737563763265328032328072838273803232807263b08280323280 3 6 (-2111913671677) box12112_29_gram193 box12112_29_gram200
private theorem box12112_29_gram192_checked : box12112_29_gram192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram191_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram192_run box12112_29_gram192_left_eq box12112_29_gram192_right_eq box12112_29_gram193_checked box12112_29_gram200_checked

def box12112_29_gram211 : Tree 12 := .split 6 0x728575327563763272836532 3 6 (-13858654528021) box12112_29_gram212 box12112_29_gram225
private theorem box12112_29_gram211_checked : box12112_29_gram211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram210_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram211_run box12112_29_gram211_left_eq box12112_29_gram211_right_eq box12112_29_gram212_checked box12112_29_gram225_checked

def box12112_29_gram210 : Tree 12 := .split 0 0x0 2 3 (41425312911852) box12112_29_gram211 box12112_29_gram238
private theorem box12112_29_gram210_checked : box12112_29_gram210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram209_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram210_run box12112_29_gram210_left_eq box12112_29_gram210_right_eq box12112_29_gram211_checked box12112_29_gram238_checked

def box12112_29_gram209 : Tree 12 := .split 5 0x72635163516265326132 2 8 (-141828560338007) box12112_29_gram210 box12112_29_gram249
private theorem box12112_29_gram209_checked : box12112_29_gram209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram208_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram209_run box12112_29_gram209_left_eq box12112_29_gram209_right_eq box12112_29_gram210_checked box12112_29_gram249_checked

def box12112_29_gram276 : Tree 12 := .split 4 0x5163516265326132 2 8 (-141828560338007) box12112_29_gram277 box12112_29_gram312
private theorem box12112_29_gram276_checked : box12112_29_gram276.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram208_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram276_run box12112_29_gram276_left_eq box12112_29_gram276_right_eq box12112_29_gram277_checked box12112_29_gram312_checked

def box12112_29_gram208 : Tree 12 := .split 1 0x2130 3 6 (-2111913671677) box12112_29_gram209 box12112_29_gram276
private theorem box12112_29_gram208_checked : box12112_29_gram208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram207_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram208_run box12112_29_gram208_left_eq box12112_29_gram208_right_eq box12112_29_gram209_checked box12112_29_gram276_checked

def box12112_29_gram207 : Tree 12 := .split 0 0x0 2 3 (53523501159865) box12112_29_gram208 box12112_29_gram331
private theorem box12112_29_gram207_checked : box12112_29_gram207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram191_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram207_run box12112_29_gram207_left_eq box12112_29_gram207_right_eq box12112_29_gram208_checked box12112_29_gram331_checked

def box12112_29_gram191 : Tree 12 := .split 1 0x6130 2 8 (-164328847472840) box12112_29_gram192 box12112_29_gram207
private theorem box12112_29_gram191_checked : box12112_29_gram191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram77_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram191_run box12112_29_gram191_left_eq box12112_29_gram191_right_eq box12112_29_gram192_checked box12112_29_gram207_checked

def box12112_29_gram77 : Tree 12 := .split 1 0x6032 3 6 (-25605395384364) box12112_29_gram78 box12112_29_gram191
private theorem box12112_29_gram77_checked : box12112_29_gram77.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram76_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram77_run box12112_29_gram77_left_eq box12112_29_gram77_right_eq box12112_29_gram78_checked box12112_29_gram191_checked

def box12112_29_gram76 : Tree 12 := .split 1 0x3280 2 3 (77719877655891) box12112_29_gram77 box12112_29_gram380
private theorem box12112_29_gram76_checked : box12112_29_gram76.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram75_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram76_run box12112_29_gram76_left_eq box12112_29_gram76_right_eq box12112_29_gram77_checked box12112_29_gram380_checked

def box12112_29_gram385 : Tree 12 := .split 1 0x6032 3 6 (-49098877097051) box12112_29_gram386 box12112_29_gram409
private theorem box12112_29_gram385_checked : box12112_29_gram385.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram384_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram385_run box12112_29_gram385_left_eq box12112_29_gram385_right_eq box12112_29_gram386_checked box12112_29_gram409_checked

def box12112_29_gram384 : Tree 12 := .split 0 0x0 2 3 (60879900277411) box12112_29_gram385 box12112_29_gram434
private theorem box12112_29_gram384_checked : box12112_29_gram384.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram383_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram384_run box12112_29_gram384_left_eq box12112_29_gram384_right_eq box12112_29_gram385_checked box12112_29_gram434_checked

def box12112_29_gram383 : Tree 12 := .split 2 0xb2637263 2 8 (-74327698933507) box12112_29_gram384 box12112_29_gram491
private theorem box12112_29_gram383_checked : box12112_29_gram383.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram382_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram383_run box12112_29_gram383_left_eq box12112_29_gram383_right_eq box12112_29_gram384_checked box12112_29_gram491_checked

def box12112_29_gram585 : Tree 12 := .split 4 0x5120506365326032 2 8 (-96827986068340) box12112_29_gram586 box12112_29_gram619
private theorem box12112_29_gram585_checked : box12112_29_gram585.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram531_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram585_run box12112_29_gram585_left_eq box12112_29_gram585_right_eq box12112_29_gram586_checked box12112_29_gram619_checked

def box12112_29_gram531 : Tree 12 := .split 0 0x0 3 6 (-2111913671677) box12112_29_gram532 box12112_29_gram585
private theorem box12112_29_gram531_checked : box12112_29_gram531.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram507_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram531_run box12112_29_gram531_left_eq box12112_29_gram531_right_eq box12112_29_gram532_checked box12112_29_gram585_checked

def box12112_29_gram507 : Tree 12 := .split 0 0x0 2 3 (60879900277411) box12112_29_gram508 box12112_29_gram531
private theorem box12112_29_gram507_checked : box12112_29_gram507.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram506_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram507_run box12112_29_gram507_left_eq box12112_29_gram507_right_eq box12112_29_gram508_checked box12112_29_gram531_checked

def box12112_29_gram506 : Tree 12 := .split 2 0x65326130 2 8 (-74327698933507) box12112_29_gram507 box12112_29_gram634
private theorem box12112_29_gram506_checked : box12112_29_gram506.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram382_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram506_run box12112_29_gram506_left_eq box12112_29_gram506_right_eq box12112_29_gram507_checked box12112_29_gram634_checked

def box12112_29_gram382 : Tree 12 := .split 1 0x6032 3 6 (-25605395384364) box12112_29_gram383 box12112_29_gram506
private theorem box12112_29_gram382_checked : box12112_29_gram382.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram381_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram382_run box12112_29_gram382_left_eq box12112_29_gram382_right_eq box12112_29_gram383_checked box12112_29_gram506_checked

def box12112_29_gram381 : Tree 12 := .split 1 0x4285 2 3 (92432675890982) box12112_29_gram382 box12112_29_gram643
private theorem box12112_29_gram381_checked : box12112_29_gram381.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram75_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram381_run box12112_29_gram381_left_eq box12112_29_gram381_right_eq box12112_29_gram382_checked box12112_29_gram643_checked

def box12112_29_gram75 : Tree 12 := .split 0 0x0 2 8 (-119328273203173) box12112_29_gram76 box12112_29_gram381
private theorem box12112_29_gram75_checked : box12112_29_gram75.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram75_run box12112_29_gram75_left_eq box12112_29_gram75_right_eq box12112_29_gram76_checked box12112_29_gram381_checked

def box12112_29_gram1 : Tree 12 := .split 0 0x0 3 6 (-72592358809738) box12112_29_gram2 box12112_29_gram75
private theorem box12112_29_gram1_checked : box12112_29_gram1.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram0_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1_run box12112_29_gram1_left_eq box12112_29_gram1_right_eq box12112_29_gram2_checked box12112_29_gram75_checked

def box12112_29_gram698 : Tree 12 := .split 5 0x75637683516265326132 2 8 (-141828560338007) box12112_29_gram699 box12112_29_gram726
private theorem box12112_29_gram698_checked : box12112_29_gram698.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram697_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram698_run box12112_29_gram698_left_eq box12112_29_gram698_right_eq box12112_29_gram699_checked box12112_29_gram726_checked

def box12112_29_gram741 : Tree 12 := .split 8 0x756372637683b2635163516265326132 2 8 (-141828560338007) box12112_29_gram742 box12112_29_gram767
private theorem box12112_29_gram741_checked : box12112_29_gram741.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram697_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram741_run box12112_29_gram741_left_eq box12112_29_gram741_right_eq box12112_29_gram742_checked box12112_29_gram767_checked

def box12112_29_gram697 : Tree 12 := .split 1 0x2130 3 6 (44875049753697) box12112_29_gram698 box12112_29_gram741
private theorem box12112_29_gram697_checked : box12112_29_gram697.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram696_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram697_run box12112_29_gram697_left_eq box12112_29_gram697_right_eq box12112_29_gram698_checked box12112_29_gram741_checked

def box12112_29_gram780 : Tree 12 := .split 1 0x2130 3 6 (44875049753697) box12112_29_gram781 box12112_29_gram814
private theorem box12112_29_gram780_checked : box12112_29_gram780.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram696_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram780_run box12112_29_gram780_left_eq box12112_29_gram780_right_eq box12112_29_gram781_checked box12112_29_gram814_checked

def box12112_29_gram696 : Tree 12 := .split 0 0x0 2 3 (53523501159865) box12112_29_gram697 box12112_29_gram780
private theorem box12112_29_gram696_checked : box12112_29_gram696.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram684_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram696_run box12112_29_gram696_left_eq box12112_29_gram696_right_eq box12112_29_gram697_checked box12112_29_gram780_checked

def box12112_29_gram684 : Tree 12 := .split 3 0x613086736032 2 8 (-164328847472840) box12112_29_gram685 box12112_29_gram696
private theorem box12112_29_gram684_checked : box12112_29_gram684.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram683_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram684_run box12112_29_gram684_left_eq box12112_29_gram684_right_eq box12112_29_gram685_checked box12112_29_gram696_checked

def box12112_29_gram875 : Tree 12 := .split 1 0x2130 3 6 (91862013179071) box12112_29_gram876 box12112_29_gram911
private theorem box12112_29_gram875_checked : box12112_29_gram875.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram859_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram875_run box12112_29_gram875_left_eq box12112_29_gram875_right_eq box12112_29_gram876_checked box12112_29_gram911_checked

def box12112_29_gram859 : Tree 12 := .split 1 0x6582 2 3 (53523501159865) box12112_29_gram860 box12112_29_gram875
private theorem box12112_29_gram859_checked : box12112_29_gram859.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram851_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram859_run box12112_29_gram859_left_eq box12112_29_gram859_right_eq box12112_29_gram860_checked box12112_29_gram875_checked

def box12112_29_gram851 : Tree 12 := .split 1 0x6130 2 8 (-164328847472840) box12112_29_gram852 box12112_29_gram859
private theorem box12112_29_gram851_checked : box12112_29_gram851.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram683_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram851_run box12112_29_gram851_left_eq box12112_29_gram851_right_eq box12112_29_gram852_checked box12112_29_gram859_checked

def box12112_29_gram683 : Tree 12 := .split 0 0x0 3 6 (68368531466384) box12112_29_gram684 box12112_29_gram851
private theorem box12112_29_gram683_checked : box12112_29_gram683.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram682_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram683_run box12112_29_gram683_left_eq box12112_29_gram683_right_eq box12112_29_gram684_checked box12112_29_gram851_checked

def box12112_29_gram682 : Tree 12 := .split 1 0x3280 2 3 (77719877655891) box12112_29_gram683 box12112_29_gram924
private theorem box12112_29_gram682_checked : box12112_29_gram682.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram681_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram682_run box12112_29_gram682_left_eq box12112_29_gram682_right_eq box12112_29_gram683_checked box12112_29_gram924_checked

def box12112_29_gram974 : Tree 12 := .split 0 0x0 3 6 (44875049753697) box12112_29_gram975 box12112_29_gram1024
private theorem box12112_29_gram974_checked : box12112_29_gram974.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram964_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram974_run box12112_29_gram974_left_eq box12112_29_gram974_right_eq box12112_29_gram975_checked box12112_29_gram1024_checked

def box12112_29_gram964 : Tree 12 := .split 0 0x0 2 3 (60965778312486) box12112_29_gram965 box12112_29_gram974
private theorem box12112_29_gram964_checked : box12112_29_gram964.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram963_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram964_run box12112_29_gram964_left_eq box12112_29_gram964_right_eq box12112_29_gram965_checked box12112_29_gram974_checked

def box12112_29_gram963 : Tree 12 := .split 2 0x61306032 2 8 (-74327698933507) box12112_29_gram964 box12112_29_gram1063
private theorem box12112_29_gram963_checked : box12112_29_gram963.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram962_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram963_run box12112_29_gram963_left_eq box12112_29_gram963_right_eq box12112_29_gram964_checked box12112_29_gram1063_checked

def box12112_29_gram1073 : Tree 12 := .split 1 0x2130 3 6 (91862013179071) box12112_29_gram1074 box12112_29_gram1101
private theorem box12112_29_gram1073_checked : box12112_29_gram1073.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1069_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1073_run box12112_29_gram1073_left_eq box12112_29_gram1073_right_eq box12112_29_gram1074_checked box12112_29_gram1101_checked

def box12112_29_gram1069 : Tree 12 := .split 1 0x6582 2 3 (60965778312486) box12112_29_gram1070 box12112_29_gram1073
private theorem box12112_29_gram1069_checked : box12112_29_gram1069.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1068_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1069_run box12112_29_gram1069_left_eq box12112_29_gram1069_right_eq box12112_29_gram1070_checked box12112_29_gram1073_checked

def box12112_29_gram1068 : Tree 12 := .split 2 0x61308673 2 8 (-74327698933507) box12112_29_gram1069 box12112_29_gram1116
private theorem box12112_29_gram1068_checked : box12112_29_gram1068.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram962_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1068_run box12112_29_gram1068_left_eq box12112_29_gram1068_right_eq box12112_29_gram1069_checked box12112_29_gram1116_checked

def box12112_29_gram962 : Tree 12 := .split 0 0x0 3 6 (68368531466384) box12112_29_gram963 box12112_29_gram1068
private theorem box12112_29_gram962_checked : box12112_29_gram962.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram961_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram962_run box12112_29_gram962_left_eq box12112_29_gram962_right_eq box12112_29_gram963_checked box12112_29_gram1068_checked

def box12112_29_gram961 : Tree 12 := .split 1 0x4285 2 3 (92604431961133) box12112_29_gram962 box12112_29_gram1121
private theorem box12112_29_gram961_checked : box12112_29_gram961.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram681_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram961_run box12112_29_gram961_left_eq box12112_29_gram961_right_eq box12112_29_gram962_checked box12112_29_gram1121_checked

def box12112_29_gram681 : Tree 12 := .split 0 0x0 2 8 (-119328273203173) box12112_29_gram682 box12112_29_gram961
private theorem box12112_29_gram681_checked : box12112_29_gram681.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram680_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram681_run box12112_29_gram681_left_eq box12112_29_gram681_right_eq box12112_29_gram682_checked box12112_29_gram961_checked

def box12112_29_gram1180 : Tree 12 := .split 2 0xb3868673 2 8 (-119328273203173) box12112_29_gram1181 box12112_29_gram1204
private theorem box12112_29_gram1180_checked : box12112_29_gram1180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram680_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1180_run box12112_29_gram1180_left_eq box12112_29_gram1180_right_eq box12112_29_gram1181_checked box12112_29_gram1204_checked

def box12112_29_gram680 : Tree 12 := .split 0 0x0 3 6 (115355494891758) box12112_29_gram681 box12112_29_gram1180
private theorem box12112_29_gram680_checked : box12112_29_gram680.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram0_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram680_run box12112_29_gram680_left_eq box12112_29_gram680_right_eq box12112_29_gram681_checked box12112_29_gram1180_checked

def box12112_29_gram0 : Tree 12 := .split 5 0x3210b387b89740316320 3 6 (21381568041010) box12112_29_gram1 box12112_29_gram680
private theorem box12112_29_gram0_checked : box12112_29_gram0.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_start = true :=
  Tree.checkToFrom_split_eq box12112_29_gram0_run box12112_29_gram0_left_eq box12112_29_gram0_right_eq box12112_29_gram1_checked box12112_29_gram680_checked

def box12112_29 : CoherenceTree 12 := .box box12112_29_gram0

theorem box12112_29_checked : box12112_29.withAngles row12112Pattern row12112Orientation.signs row12112Cuts
    (fun _ _ => false) (209144703789039, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12112Pattern) (s := row12112Orientation.signs) (cuts := row12112Cuts)
    (finish := (fun _ _ => false)) (b := (209144703789039, 209329421742506)) (t := box12112_29_gram0)
    box12112_29_start_eq box12112_29_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
