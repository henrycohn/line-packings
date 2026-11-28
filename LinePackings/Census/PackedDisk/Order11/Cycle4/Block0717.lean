module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0717

private def images : List Nat := [
  0x114f9205561a02449ea202b03329283c0450d2c3008a7c902a30d00118f9205559a148cd834bc0451c12512157a4676ccd0a90026bd0a038c29d57069531ac9834bc0451cf58a9af9004829df1536b2009053d5ea6ce00120a600914611f154c061228e834ab9980243984ac5536d64a3be202246600912612af54666754801360850e917a66c200cb0288c9522919dec71013aa60b19c4ea4c803262c50292888cc2adc833293100917a912129b0302a92398684c80155e85018e9915419e2850910200d59b980a3224548677a14ca4c0470d30351840466972c671224f01151a30d179db3a28402244874cc02560a6198e988048d1489090d81815511c28496033935612291ae9371804630ce99002ac10a12215200cb9b982019d45113164a8e202334b56338806649048bd54740809d52d58ce252286012336384a954c02262c70910a98047c94c019d32004d8214665222011f25200ca4c46715704008a918486d60e122553008f8a9917b5479d40448e02012b243ced5bead51e330112371a152004d921400118811a6b7404033208255ea93804540c2ab5125d5b01a660238e034264009af428135b8698808c3c048710069d18a8008a408d5931d533a681022c22a40229023468c701c61469369569a19d32004d8214a0118811a7574180229c6156488010235250595af9c68c1a5e0228ef1224a202b0332748b0697808a3bc0454902a30d01b2924c5c401975121ea20270330f48a9af900482aa928808c1a5c65008c9205571a0d9d1477c40448d73ab8698808c3c8487a880ac0cca808a82052619cea4d834c40451eb0930697808a3c65460d2f0114704a2c1a5e0228f4849834bc0451d42449840560675448828809b8cc310029b9948a92a0119240a8e3424244144055c6642557808a1a5869091061015599cba4dc34c40461e4022a0815186702b27915019da8]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28680 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 2, 0, 0, 0, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28681 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 0, 0, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28682 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 4, 2, 0, 0, 0, 0, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (34, 0xa1205100f531243c90312100310be121d64030f900a11d3030ef7100fa30a12700a12a80d43be0310bf0d1d520a112e030ef80a126f0f2df20537ef03120f0310bd0d1cf10a11d2090ca50519a7030dc20618240519ed0311ed0311ea0311ec0311eb000a27)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28683 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 2, 0, 0, 0, 0, 5, 2, 1] 4 7 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (7, 0x1909011909001d0c341b08bb1908f417000b1508c6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28684 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 0, 0, 0, 5, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (90, 0x3414e634165e3414c93415d00d36ec31146e3113d20d190b311566341462311517090ca63113560d18cf33092e1908de3114933114912e0c2920132f2c12f32738d5030a0d0309f4271a230309bd20132a03099d2c12fe2013440d38c70309f50d1a1020132003099e2013430537f2030a0c0309f30d1a06201329090ca80519ab2b2286271a1520131320133220132e275862295cee2738d2271a1e2738cc271a1620132820131f20133a2013422454ec0d38c40d1a0a20131e2013390537de2337f90537ec0d1a02090ca92319b30519a2030a05030a02030a04030a030309dd0309da0309dc0309db2013021f09a21f097a19091219091119091019090f19090e19090d1700131508d21b08d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28685 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 4, 2, 0, 0, 0, 0, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28686 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 4, 2, 0, 0, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28687 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 4, 2, 0, 0, 0, 0, 5, 2, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28688 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 4, 2, 0, 0, 0, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28689 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 4, 2, 0, 0, 0, 0, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (20, 0x480b13470a5a3a2af43f2a93443a05430b0e3d1b1040279f40279e3f2a90391b763a2af33a3a103d1b343a2af0233832391b152319fa2319e2370942)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28690 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 0, 2, 0, 3, 4, 2, 0, 0, 0, 0, 5, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (96, 0x50410a8860af8860b39557a3792cd2792ccb932e869014fb8e3a388c0e43295d38295d2e295d35295d3e5a30a5504bfa8b75da5041098860b18860ae8860b25a30a4504bfc50410b8860b0574574574572574dbc574dba5052b0871599792cdd8422bd8422ba8422bb8422bc830a6a690b6e802fac64284764284a7c1b837f53f46e7a947c1de07b6929792cd9792cd6793a3b76599d7465a572698a7015536e7a936d607f6b5953690f1e6702e56703bf690b6c642849631ad56702e35f0bb2642843631ad64d02fb585607504bf4585608574db8600f1d5f10a95857325857305c57bb5a30a3504bf9585733504108585731574db3574db15052af550165520eea293db6293da2293dad293dba504bf84f52794f52724b03954d04114b014c),
      (41, 0x792cde793a3c802fab504bf69c7813792cd7793a39295d01504bf58b75c49c7812504bf79c7814574579574dc05052ae792cda6428468860a6792cd37659bc295d128860a86b590e8860a7574dbe932e876428428860a9932e80765a7f295d3b6b58f09a0fa46310a56310a9990ac8962f95962f9c5a30a6504bfb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28691 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 0, 2, 0, 3, 4, 2, 0, 0, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28692 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 0, 3, 4, 2, 0, 0, 0, 0, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28693 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 2, 0, 3, 4, 2, 0, 0, 0, 0, 5, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (68, 0x480b10470a543a292e3f2cb93a3995430af23d1b0f3f2cb43a292d3a39943d1b333a292a392bcc2319fb2319e3b32275b12277af21983d1a96480b0fad2db83a29278b75b73a29283f2cb8573461574575574dbd3a398f3a39913d1b553d1b09aa32f3a92db53a2926a654b3574db43a398e3d1b64a5270f3a292323385023381f090ca22319b22319f72319da2319f3470aa157326fa32d95a32d943a291d574cfc3a3989a00a063d1b753d1b203d1b123a291e3a291a2338312338349e2e7d090ca02319e52319eb2319e0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28694 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 4, 2, 0, 0, 0, 0, 5, 2, 1] 5 7 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (4, 0x370944b5090b37092fb508e3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28695 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 4, 2, 0, 0, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28696 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 4, 2, 0, 0, 0, 0, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (15, 0xa32d06a33a41ba27cdba279ea32d04b92e8f3d1b23430b0d3a2978233833b93db12319e4b61b14b61b1537092d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28697 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 4, 2, 0, 0, 0, 0, 5, 2, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28698 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 2, 0, 0, 0, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28699 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 0, 0, 5, 2, 1] 5 18 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (24, 0xc41598c41678c715c3c41661c71553c415d3c41689c41677c41660c41688c4150dc1159bc11543c415b7c415d2c4150cc1155ac1150fc414fbc30ce5c1139dc1134fbf1789bd0945)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28700 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 0, 5, 2, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28701 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28702 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28703 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28704 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 1, 0, 0, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28705 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28706 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28707 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28708 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28709 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28710 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 1, 1, 0, 0, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28711 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 1, 0, 0, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28712 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 1, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28713 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 1, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28714 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 5, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28715 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28716 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 0, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28717 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28718 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 2, 0, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28719 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 2, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0717
