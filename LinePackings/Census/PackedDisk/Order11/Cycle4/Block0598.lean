module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0598

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23920 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 0, 2, 2, 1] 5 30 w = true :=
  ⟨unpackHints 4 16 72 [
      (3, 0x98094708c853230b9098094708c853230b7498094708c853230b8c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23921 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 2, 1] 4 3 w = true :=
  ⟨unpackHints 4 16 72 [
      (2, 0x9901580906629e1348a89128100a71980ce8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23922 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23923 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23924 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23925 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23926 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23927 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 1, 1, 0, 0, 0, 3, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23928 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 1, 0, 0, 0, 3, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23929 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 0, 0, 3, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23930 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 0, 3, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23931 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 3, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23932 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 3, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23933 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 1, 1, 0, 0, 0, 3, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23934 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 1, 1, 0, 0, 0, 3, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23935 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 1, 0, 0, 0, 3, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23936 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 1, 0, 0, 0, 3, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23937 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 1, 1, 0, 0, 0, 3, 2, 1] 3 7 w = true :=
  ⟨unpackHints 4 16 72 [
      (2, 0x10469315472210b73010c2721548b240b74)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23938 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 1, 0, 0, 0, 3, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23939 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 0, 3, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23940 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 3, 2, 1] 2 3 w = true :=
  ⟨unpackHints 4 16 72 [
      (1, 0x3b5434901910a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23941 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 3, 2, 1] 4 15 w = true :=
  ⟨unpackHints 4 16 72 [
      (6, 0x3004e411526d234bc200082519927c5300c6008c4621d48cd70b6d201426228e9c4e16790104a3220e9d5b2f8200000111486bcf910f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23942 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 3, 2, 1] 5 31 w = true :=
  ⟨unpackHints 4 16 72 [
      (12, 0x188272990acd259862300a708d34c2b6255010c2621d48cd7592f0088643150ac9f28752018e15148944f65d9011426228e9c4e344e6100e518548a24624e008c4431d0acd628480090432a0e9d5b2ee5201426228e9c4e168a201426228e9c4e3466000826214e9c4e00f8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23943 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 3, 2, 1] 4 14 w = true :=
  ⟨unpackHints 4 16 72 [
      (11, 0x1142a19927c5312a930044729149c1b28591180e43092a2a31b30000826214e9c4e032d100c472990acd20be850082a19927c532d8f011426228e9c4e166200082519927c5302e48564e13500228e26c10104653912ac1a286e01048640d2a3972edf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23944 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 3, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23945 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 3, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23946 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 3, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23947 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 3, 2, 1] 3 7 w = true :=
  ⟨unpackHints 4 16 72 [
      (29, 0x120c0811556c9f3a08010c2621548c9e2aa201102519927d232a631280443250abcf651d85112335c022c7817701840711905cd2028b010486494ea44e1550008c0711135c1b004350880919147c1a5a7b50880919147c1a5a70120c0811556c9f1a7e010c2621548c9e0fb01200482a4eab4f15b3010c2921547c1a0a7f0104653992ac53121f94102700cd2aea26f30104653992ac532cb700102700cd2ae2913b200486494ea44e15aa0104653250abd30b7a12080819d26d560f7601102519927d230ee901102519927d230f6f0080643a0a934a015e010c2522127d5a0ae201102a19927c570cf012080819d26d56134b0104653250abd30b82200c2522127d5a0b82)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23948 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 3, 2, 1] 4 15 w = true :=
  ⟨unpackHints 4 16 72 [
      (6, 0x32040711955ce22835130c0711135c2b0b2d100ce4520a934a1a8984902700cd2aea26bb11804729149c1b0b8711006431d0acd60b81)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23949 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 3, 2, 1] 4 6 w = true :=
  ⟨unpackHints 4 16 72 [
      (3, 0x104643150ac9f0b92010c2621527c2a0a7b12080519d06d660cea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23950 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 3, 2, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23951 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 3, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23952 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 3, 2, 1] 5 31 w = true :=
  ⟨unpackHints 4 16 72 [
      (23, 0x11424328f3c6714e47cead3c14349011f941180c711135c2b0b3103e4d3c14349010190100c4431d05d660be07c2ad3c94349011f9f7c2ad3c94349011fa151012608d14bab0e830100a608d14ba700947c2ad3c94349011f9d7c2ad3c94349011f9eabe6d3c14349011f96abe6d3c14349011f95abe0d3c94349011fa4abe0d3c94349011fa3abe0d3c94349011fa2ac9cd3c14349011f22abe0d3c94349011fa05100c909113bea13125100c909113bea1331ac9cd3c14349011f215100c909113bea132d000823298e4ce200eb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23953 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 3, 2, 1] 3 3 w = true :=
  ⟨unpackHints 4 16 72 [
      (1, 0x24008d3a9f910b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23954 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 3, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23955 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 3, 2, 1] 2 3 w = true :=
  ⟨unpackHints 4 16 72 [
      (59, 0x1046539948cd3457a83a466008b1a6a57a6010486514e9c4e33af201cc32852a223784f55080909113bda5d39011c6609534c6a5a44a3a066008b1a6656e9a3a066008b1a6656e803a066008b1a66055f010486514e9c4e165204a0d13d00228e049a02880909113bda040f12804432927c4f79f2201d0518549a1a74489550f3360022c78b032018e518548a24624d2018e518548a24624f1200492a906bcf471774080a9a491adb883da490f3360022c78b1101046539948cd34dc10088e519148c9a84b20088c32910ac9f84aa0490f3360022c7087102880909113bda05e52018a708d34c2b625c1200492a906bcf1ef61200492a906bcf480701046a31527c532d8204a0d13d00228e049b04a0d13d00228e049c01046532927c53123e0114271a134d5b729aa224f14540230e8b2a0184a811d26d5271bf128066228e9c4a7cd755080909113bda5d1301142619d14ceb5af830048241cc9d57717b008ce411526d234bc301142619d14ceb5b08008064424a7b4a017c0104862a8e9c4e32fe74080a9a491adb883c02880909113bda05e3a490f3360022c78b1001046532927c532cd80088c41a127d562fad0088a3220e9d5b2f85008065224c8bca074f02880909113bda05e1001025008f3b2391622004862a8e9c4e15b6008048224e5b4f00f62004862a8e9c4e15b82004862a8e9c4e330001046532927c53124420046532927c532cdf00080509113bda9184)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23956 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 3, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23957 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 3, 2, 1] 7 127 w = true :=
  ⟨unpackHints 4 16 72 [
      (96, 0x3400274aac4acb4c31010c2729954ce24d5140a4a800cf2b6a494b2024a608d14bab2a0040a4a800cf2b6a494c2018a708d34c2b433d010c2a29934c5e3a2601046532927c531b5e01046532927c533a3a3400274aac4acb4c32010c262a934c5e2cfc0104692a906bd30be60104692a906bd30bc001046532927c531b6101046532927c533a3d1208054a913bda47102024a608d14bab0e6e011025328f3c6732f29550f3360022c78b02408c092a8d2be372a58184093aad2ad24c33011cc32852a223686a9550f3360022c78b149550f3360022c78af49560d13d00228e48e29560d13d00228e48e1600c2a11534c5e10a78184093aad2ad24c3430184709135c2b590512804452506bcf653440a4a800cf2b6a693b40a4a800cf2b6a690a80a48700cd2aea173740a4a800cf2b6a69c960144708d34c2b14f90180274a0c4acb04e200a4a400cf2b62067d01a0e4004d2aa707fc0090a800cf2b66069200144608d14ba70091120048524e5b4f16449520d13d00228e490204a0d13d00228e049912804452506bcf657d408c092a8d2be3715f8184093aad2ad24b7b30102711955ce259ca9550f3360022c78b01408c092a8d2be371e7101c6411526d23290430102711955ce259250104a331d0acd265828184093aad2ad24b7c808c0aa24b2b5f1ac48184093aad2ad24c3510144419d06d662903018027426c4acb04c90380434a086ac60809008c042a4d2be30748000c2611534c5e00b61200484aae5b4f15497521303082428f3a86000c2911514bda003a1200484aae5b4f154a12804452506bcf65a6822b23080e5918813f008c08224b2b5f0160018027426c4acb04ca50880a22513bda65fa50a48600913bab6f8750a48600913bab6f8d50a48600913bab6f8a74e1503082428f506783804352486ac6894312804452506bcf658a40a505008f3b2b38a71200654a8c8bca717150880a22513bda66492028c509113be62e4e0194224a0e4d5b7ccd40a505008f3b2b38a050a48600913bab86770104a33a126d5279cb01a122094c4d5e7cd9010c262a934c5e1b733400274aac4acb4b7a80a8e4008d3aa709c800a085008f3b27056b010c262a934c5e12581200484aae5b4f15a1010c2a2a514bda0b8b1200484aae5b4f15a212804452506bcf65a7010c2a2a514bda0b9d50880a22513bda66d3010c262a934c5e1276),
      (1, 0x3400274aac4acb52b1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23958 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 3, 2, 1] 5 7 w = true :=
  ⟨unpackHints 4 16 72 [
      (5, 0x1046552506bd30b8312080942af3b5615a312080942af3b56154b008064424a7b4a016a011029328f3c571349)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23959 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 3, 2, 1] 5 31 w = true :=
  ⟨unpackHints 4 16 72 [
      (21, 0x1046431527d231b7aac9ae3c14349011f25ac9ae3c14349011f280104642a506d5f0bb42018a708d34c2b15097d5b03c94349011faa951ae3c14349011f24049ae3c143490101871200434a0e5d5b154f000c2611514be600397c9b03d14349011fafa41ae3c94349011f31010c2729934c6a12031200434a0e5d5b15a8010c262a514bea0b89010c262a514bea0b9101046431527d23126b7d1b03c94349011fabac9ae3c14349011f26000805090f3b62911d200483298e9d2215b0)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0598
