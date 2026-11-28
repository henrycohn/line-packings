module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0019

private def images : List Nat := [
  0x122137808aa30c20199241150a38127a46c82880308066490453eb0752291b24a200d1a3d236494401a557a46c8288032e9148dd2610060414403e4c48cf501150408ce9b4138288fab4e34d048744803324a1ba914c9860114f01152408d0ab4c40090e62a33aa84884c8033a8c32040242547b56a12215200ce9b2a243a240199253c4884c803328a8090e990066514e9452365144019f251011a312338910abc0454986ac14403e4c48cf193d23651440180454266121d462e9148dd3610068008a92046755ab945237518401a125100fa31233d60f48d9251006a41e91b24a200c083d23649440180243a2401992524748be6c200cb79e558b544009149998f1008a82004408d07526b69015829f369c692024c546af38d240398a9d2271a5b512206011d35ba82440c02326b40a06036ae9acb3a198f1008a82275331e201150430c400a2a955e97188013152ac52ea19911008a9218071853a41654bcf2ab5504080478e914b26b300913d1ed54902011b533a2201152446a67340244944138066208a95600709103008c9ac520198822a1470010511f369c6981e8d7c94400911049447d5a71a455441e022a4c30aa893c045458669e557c1440090d3d1f1928801204e200c8542b368182338888564a9020a23ead38d22800ce511899d1279c5eca2840230c400a6aa3e29754488180464d691c66b755a6012239a56eab4c02220674c402328a740489180465572320406d1517958092891abce34baa66444022a48acccc78804541009998f1008a8222061853a39654c80c30a3472ca9001861464e5952d999d11008aa2192011461221470d347c64c3008a6c8488180475566800486114facdd212206011955ac738a5d461006ac4cc788045490e999911008aa200481853abdab4808e30a7483569120c0239948cd60230c28d1d35a44e300936522958a06011cca4d2b150c0245927a56241006532b38be0d12246011d55890401a4aa45ed12080329949c5e022046942ab6bcd00090c22a9373260228c2442ae120067288c8d64670048611548cc043090c755738cd7148dd46100648e935c5c6011891ceab8b8c0232ad33a2201152441a674c4022a8848e335d1c6011891d22b938c02308092a1479c696101262a9138d2e12880349948a5e24180483a935b4ce1009044aad5c1c2448c0232ab12880331d49a62a930808d1c919e8e332220115243a0664c4022a88,
  0x8e11a748a56d012461468e6ad2022a51119947228e8a46c928803522f48d9251006abd440464c48ce022a91119937200454248119d56c28f48d92510069414403e8c48ce243ab1200cc928158288f9b4e34d448740c02326b049861468e59531011523090ea31a244246011d55810233a50595b46008e988cbac11401191119737224022a06121d46280464c46756089008a888cca390e122123008caae66651e201150409860123493d2b]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g760 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 3, 0, 3, 0, 4, 5, 2, 1, 0, 0, 0, 0, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (56, 0x1416388d077282a6fae33250118091e0c0445c124d6a092631170e7e0b447385a24d62b3112141636810d7ac086bd813276a1295980a0b1b0407032203818130d44080e0284a56dc0926b41115b4880e02c3a33f81f19cd0e8cfe869206c34903218485e0b8ce9054662c26191e1112e1072c7e81173d01ab2ac0a28a1072c7881173cc1ab4f20a2b4705179b8249ad8124c680926320338a901173c808b9f2045cf8022e778087fa8043fd60020e7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g761 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 0, 4, 5, 2, 1, 0, 0, 0, 0, 0] 8 30 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (5, 0x39157b1d87e20ec3f08722af8370a7e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g762 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 4, 5, 2, 1, 0, 0, 0, 0, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g763 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 5, 2, 1, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g764 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 4, 5, 2, 1, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (18, 0xa8906852399e2884dc13c93fc9642684d2f1a2592b31215fac883fee461f4c230f989107ebc8426584012022009018fc56a07817123c0b91)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g765 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 4, 0, 4, 5, 2, 1, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x2c055d2686b3d4251329a1aca33931ba7d2cf134358e9a1ac94e0ff62686b40fe437c7d228f3e914726087193043869422924b8b531f4923cfa492a94221142854ba142a58ee144a7d248e49241918c38dd24905a924833492417a4920a8a47340630e3248a41ea4520f906181a8e0c214680e0a142a651411ba89002d43902021c80f90e408287203f42854aa142a4d0a1528850a92418608a043104fa41ea7f20173e907c9f483dcfe403a7f201c3e907e9fc8060fa41f47d20f83d063b9e43c04ee144871306038a066134bc6cc61c6a745f5b39410a1c4c168e2818e644bd33792ac98c38c4ce4b446725a336b45b98c38d8d6d2606881493393179913b64c898e23f10e4300ffa98c38ccc03fe6601ff4300ff81787d20b803125c01871f8aa79682ea4b0158c560039),
      (35, 0x249207124903a92481a291ccfa4920f0a2123c51099455927f2a484c14251404d2f1953b87aa84a261524aac6725a43440a429dc3e0ce4c669f4b3b4e0ff42707fb5383fd2a21f40520fa1a887c91383f549a108f4d0847268424d3421209a10924d084c1602aecb0157a580abc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g766 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 0, 4, 5, 2, 1, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g767 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 5, 2, 1, 0, 0, 0, 0, 0] 8 190 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (20, 0x5c0b531bc84c8de425e300bbe5b9032adc818c5c367c7f1f66170d612d07d05683e8cb41f285a0f928b46de9661768b10a2f578733abc39995a2a127a0a2f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g768 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 5, 2, 1, 0, 0, 0, 0, 0] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g769 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 4, 5, 2, 1, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g770 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 5, 2, 1, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g771 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 2, 1, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g772 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 5, 5, 2, 1, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (54, 0x1a81812d40c086604913603021b01802d80c006a0615b5030a9981272cc09385f04752f823a57c11d8be08eb5e00043503009a81800d40c016b04913503059a8182ad212af69095834430918412a0ce094f5d00043302429981212be08cc5f0465af823397c119ac20c7d61063e30831f98418f6ca0a1b640cca308322984198cc20cd1610644b106619841910c20cc5638641310661d841904c008be5f045faf00005780008ba0001)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g773 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 5, 5, 2, 1, 0, 0, 0, 0, 0] 4 11 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (32, 0x6c0615b944abdce1848d80c166d0475b1c32258e18f6da08cd6c06153944ac1b01804d80c156b049c38ccedd886facc70cc56386443806619ac1212d609396d047636823a5bc676ec70cd163866331c3229b83328c70c7e63863e3582429b4119cda08cb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g774 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 5, 2, 1, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g775 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 5, 2, 1, 0, 0, 0, 0, 0] 5 23 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (8, 0x6384a83b4253db411d4c70c7d75850db682331b4117ee808be)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g776 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 0, 4, 5, 5, 2, 1, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (63, 0x3d8300de8123cf60c1d7b060d3d02381a4256cd212b56106403484ae1841920c20cca61066abc0662d84191ef60c257b0613bd830a1ec184cf60c317f86073d830c1ec185af409337904733f02391e811e2fa000a7b060fb443031dc0030f208d77d00033484ab5a21816f80c1777002bbd82ff5ec17f4f60c107b06093d8304dec1822d212b369095a3484ac9a42562d10c0f77000bbd02411e41190c20c7f61066a3083235841992c20cd3780cc2308322d84198ec20c8c610664308334984191cee0058)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g777 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 4, 5, 5, 2, 1, 0, 0, 0, 0, 0] 5 23 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (32, 0x838548c345ad2283f1f0d16b2850fad41c2a56123547070a90868b59c3c7be9e06faf141f8e89928043c7be60a426b091aa78292c04087d1222365f0f1ef882909b4345ac61a2d610a1f5b850facc246a960e1529070a938292c0c087d16043e4f010a86)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g778 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 5, 5, 2, 1, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g779 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 5, 5, 2, 1, 0, 0, 0, 0, 0] 6 47 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (11, 0x4287e0a36143d0d16af850fae46484b60e1525021f47810f94c582ade2c1571160ac5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g780 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 5, 2, 1, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g781 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 5, 5, 2, 1, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (20, 0x9685444b42a265418412808dc9285464984ab19c18e52612ae67063c4942a6a4011db1e095290046cc8c253a3c129d1c08d98e0476c80233e3c18eb1c08cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g782 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 5, 2, 1, 0, 0, 0, 0, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g783 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 1, 0, 0, 0, 0, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g784 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 0, 0, 0] 6 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x26216e92e0b73)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g785 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g786 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g787 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g788 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g789 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g790 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g791 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g792 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g793 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g794 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g795 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 1, 0, 0, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g796 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g797 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 1, 0, 0, 0, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g798 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g799 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0019
