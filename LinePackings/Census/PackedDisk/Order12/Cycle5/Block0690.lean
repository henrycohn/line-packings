module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0690

private def images : List Nat := [
  0x11829d9ca41a153008ea284c822573004ea2888832d3011c29d98642a91100c8a308e82a5710088a30ca83ad30004692888732915090c91816712155080c91904752f1018449220a63ad52018a81856a224f01a04a204e62ad3010cc9204eb2a910104c820caa3ad3100c89d9c4542ad0104ab38c8932910105533a776ad31000725b60f418040000f22a3269c6901055442f35b4ef0000f122513b4ab30097122555b5f15101165a7479c6910097342b27b569200d312ad54c5ed0119250910bd1e730095122135ddaf1009533ad06cd6920057332927c52b3081572212bb4ab11813732b68a4ab1101353236aa4ef100d5511974ce2f008d7222555b5f10009511a134adaf5009511a134ddaf3081742a548bcad00093119d14d56d008d5222135ddaf1181165a747a4ab100d122a934bdb7abac29b14032225abac65c240121a59d2e27100a41a0d6009271a08a5d633101165a747a46b4ac72bb60fa18043005583aec9a56561011b2a7479c696ac74bbe514180400915232ce5ce2702c72ab60f41804008d722a926be295100fb523269c690101162a7479c690100f5523269c6930817822547b4ab11815442f35b4af30817742b26aca902891122933bdb730817442b27b4ab1181583af34acad1181375ab14acad31013732b68a46b11013532d54c4ef11011552f34bced008d522a506dde910095522506dde701153119d14d6ed10093442ce5d5a70094f01a512b6a905266610104094f1181343ab68acad3081563a70baca91101742a548bced12015819d69acad1281541a169b4af0189112a934bdb701053619d6aad3100891332777a57501055522169b4ef3004f921b789575008d3232355a5f704e865ba00121a583814309169b4ab0185722a556bd3101055322177b5732014f122513b6f501057522556bcf10008f122513b575bce828b140321e500013119d14acad50995012133a6efb55c29b140322250189312ad54c5ed1290f01a512b6f5010d7122555b5f122813b322eaa4670105571a12bb5693024d121f759635010d7742b26ac69010d563a70bac690114f122513b6f561015b3a705a4674ac6ebd6136100600953011d13a6ad0101563a705a4673004f951b68956951013b322eaa4670119511a134aeefbd5c65c240121a5008d5232775a62f02c6eaa61361006010135322eaa46701151122933bdb77401422ac86cce3b55c28100a41a4d756c28100a41a4d0289511a134ddaf0285523ad06cd272381462ac8944e3008d523a776ad312015165a7479c692281563a70ba46701857232927c52b01057342b27b56903894309168c9ab0089333ab68a56d,
  0x6100ea2ac684d231008871a0aa4aed0100c92a867452310090619c895aab1225051016719951011261150bd1e7008cea2890b3269201964094e9d227800d2611c8a5d631424871814511961490a81816611d5322505081671195bd66c1a5d151006101548190cb49e541a54200576a9f180a57200d46b9690088e920ccb42ab01a12200555a1af2280ea598684d2390a90200d66b969500547118895a271011271a0aa5da5000d0611c895563008947198a95a29010ce40950bb2b34d4736aee78b8809dc715a6a77b080010cc4094eada7104ce97c6835b080919105081471197aa4736aee78b880201ca8184ca2257acce97c6c35b0802018a718549221701a049204e62a970090a81814611d3001c48184c522552014e408cc9c2b79d4715a6e77b080001c66101040952000715a6677b0800104cb40caa3a69008c861150952ef0088871a0aa4aed00886b31509228f0104ea298685a695098881016a1a4f50ac87101491a0d2018ea205681a4b0104c819caa5a6910106a2890732d320186a284e822570004aa38889322700046a308883a6b0100a9b9824522730090b284e9228d100cab388893291100c8b309092a8f10088b38ca942ad000c49204e62a9171010b29869552395db41ae0f4180401844bca0a63aa9008c4a2150732d320154718569220d0094c91814712090008a8184ca224f2300ea2ac684d232300a9bac2452270100ea298684d232018e408d69c2ab7100a81856a224db100a718549220d300449220a63ad50184c82096a2a4f0100a718549220d059d511a134acada900a8184cb224f05e8f22a3269c6905e8f122513b4ab8100a9184cb228f05a932322e5a467159487101491a0d0288c9205671a15700869b2c2442ab1180861150952ef0184c9208eb2a91118105110eacaed3004e9220465aab1100a8190ca4aef100caac10464aef510168184ca224f0100a8184ca224f100c8aba0454aed011d511a134dd6dbd4048184c5224f85c049184c5228fb54048184c5224f48ef0aadcd91804202ef5523269c6985c487181451193b544871812511910128f122513b577054048184c5224f054487181251191ad8048184c5224fbc0049184c5228f202d35322eaa467bc0487181451193adc487181251191858049184c5228f040049184c5228f050048184c5224f01046a2150732d3000048184c5224fb01d511a134acadb0eb25b60f41804b828f22a3269c69b828f122513b4abb1eae9a58b81002b82932322e5a46700886a314e8225710146a308883ad3008869290c742d50104c92146752f11200a81a44652ef2014c9205671a150104a71988952f1,
  0x33a12200555a1b712215200d76b97312250200d76b97575a066101240954008ce51190ada692280ea32c684d23008d65118e9d22934a0e408166115412912200d47c1b7800d223ac86d56315a0871812511940184c9408ab3aa950acc300948ba6971a15100975b13303086b28509228f50a96300927b229b01543090c8c9e51214c918167121522810b31c69552302890408ceacaedb466a2bd1560806801d511a4c4dd652380a9b2c24522783ac661012409540088e41a0c9daab01a0e100955b13300894419cc8da6b2280c952c67452371ad0200535a1b540a50200d76b97512a8861012819d61225051016719949ac696d6c78b880100d05110eacaed1224a81814611d69a4715d6c77b080819d2200555a1b741a12200556a9f780917200d26b9759a4715dea77b080019d0200535a1b5024715d6677b08000910200d26b975100ca71188952f1100c861150952ef]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27600 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (59, 0x7860bc47c512043eae117a798854fa408686c043ea810314782dd3c43fa07e0434260fe53d87860d03ac954043e9f0e7091002f05c0154561b53c90da81f86d1ca8348bcc191d9d0985c705d8900302188104c060bb147826faa02ec52416846a0a805d85188e4261786129d9808b9d004069ec2054fe0f046f07004a035068c0bcd1a0cd5e605ba790113dbc07c6ce0a74f304df5702192c80f9c44044f7102e8f28198dcc0ba3ce044f5801f4250092aa8029c3c00cbd1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27601 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27602 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (30, 0x6932e633e4b21923020818a484bdd001fc72a188c6e873848461256627bbea0da53d8be4920323b5c16846917308704a765c5a255c2c04cd06a0ac0ad57984bdd0205d1d81562d98a51a00501ab627a70713e555098026c4bdb4224800c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27603 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (51, 0x14d3830ade9e4546e812b7a78951ba00a69c225573992a36d094d38e081a7d252c60420639d147820c8882da50dbbd27c8a292a35009733104ee2891dcc1793465cc9908d44c846925e57512e9e80951aac4a8cf62546ad92602f4910136474aea221d4191147948dc6e6450aaa2228ec10d16cc8534f64192ae2065e10fcf05c7c25663d92441e72550ee60d07531ba39046f1c42668de48306c0c5835133d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27604 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (49, 0x3b8b8e33671c19b3830d5a792683bea34e0b69a7068cd382b04a9d9d254ed719d2f08d3750669bab634138399d1ce8cd9c2265c5e632092418e4cf48e33105ccf6f2db1b390b3018b9684c6212442e67a20df16d8c317825ccf712e5a1b1811cc8beb77a190d402ec05d97a2aa8bb05be4727a02e67ac16da1288554fe3f4bd11f951596a0250b30c5835076d21890516219949102cc570665)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27605 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 6 14 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (7, 0x1bc4d78d926bc6f079437401e9b60044d90f286b0011)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27606 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27607 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27608 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (2, 0xe12d4e708ad6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27609 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (1, 0x710d94)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27610 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27611 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (27, 0x21b900d033b60819dbd418cc7a1590090931c283199b41201720635790132de8099753fb2771fb1818fa8bec7ce4ef3dc91c9e848e0f20ab278e2933a86ac1ddc914ea3b3c76d3e13a8ed21d14fa8e68e5672c6bd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27612 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27613 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27614 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27615 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27616 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27617 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (6, 0x1193aea8bee81454d8ca24759511e732871694)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27618 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27619 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27620 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (30, 0x13e23169f117b50c6bba8043813e231a9e10b64ec8a627233a937229a9a8efe4a88c525445e9321af49000bc4c005da6002e52f015e95118c4b085aa5445f12816e893914c494787a4444d120017a8f00a6470eb520635491c1aa28d0002)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27621 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27622 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (34, 0x1701aaab70ae85c06ab2dc2ba56d7822b5061a5a0047ace75f1673afcb234365927b8ac66c61633634b01d66580eafabcead95ea3ceae169c570b4eab57e41591a8ca7bc0655b1d8aab4f75521558a88df853de03a994171441eaea5538f5227a328c0b854607a8a20e1c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27623 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 5 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27624 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27625 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (62, 0x19f7348bbce9340ce44a0672ad9a3224d3f20940cecfa067695a4c9e2856405668cb8b338fad789afcd16290682fca33e452d031a16818d595e26c7b3b93999aec76bc4d9466682032e1270fec9c2c8e98163f48d9f393b18d4ed8c5274464c1e932812359307a87f64e66469f5b1f9014f9c9e2c69971629df8b1015c186bac278e2903a86acb0d758d85ef6c75324660ed6db01c824ea3b3e7532523a8ed29d15504e8a7d6bc4dbf5de74e2fc5e957d0aa2bd033e5e26e2aef3b85740796b9cdc5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27626 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (6, 0xe694fed6cb1339a8201cd8fadab7834d41a79)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27627 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27628 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27629 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27630 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (41, 0xe66cc340cd9d2066cfda4c88a856408668cc9b338eedceb9fa818c5a7337e9b94da69c89c1ce44e3a3fb272b234f918fc8087ce4f0634cb8314efbdc70a1a78e1446f05753782be1bfda02e03db57139e7385c131c063dade16b86ff7feb785b25baa76adc84126d805636b38cdb274627350aa39b23733b3309b10068d70027)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27631 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27632 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27633 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27634 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27635 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (75, 0x4445976222c03109f95888b0f4427e4a1e5ced092e70872821c342f2a01965d092e77863418403411e1718270b8a738065f2c24b9d6125cf10ad3fa84973b422993a0a668d08aade84556e422ab820fd0e906286c8299a441207e20903f504818d81815840c094e0404a701e9207f8e3f402a909fe3946fe2a747e807e3f02c39f618c4fad0007c3af53e53fd5da9c0cf953a07c3afcbafa7bdeede68ebe9eb75ea793d77011ed2108f254327ae1f13d1ced5e4a982ebd4c179bbd7baf53bde4a9def0304e78f65abc0c131e3d162f02a1577ea1fbba09b1da9c66ec3a3175ea6aba83d51d209bee88787)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27636 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27637 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 1, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (58, 0x25978772cbc419586dfc91748248bbf5245b79922df7ca83f8e53dba9284fca93a683c9916ca4a7861253c3492a0fe467128646a8b72443c191a9ecc8d516646a7af228e047d86a74772fb23b966b1f656076a6bec87c96e41b7131daa478fb58f47dac723de3f71da93b8ed49e470fa5a2fac22f5dbaa8beb05bd77019ed210f1bf3c57ae2683d70f91e8e79b1a5d828beb09c67778e31f04917d60f8c7c12c63e08e2fac1b16ced48af87ec535386260a0512c67f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27638 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27639 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0690
