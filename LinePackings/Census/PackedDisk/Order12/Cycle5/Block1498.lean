module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1498

private def images : List Nat := [
  0x7548c50216408d26be8895ca034163028c29408dad9c904c8c501d4408d00300430a548214f33804142d45224d0588c70955819127248c042aa11a570448c02a8e30912320022425663aab2280233994942e922802332d283aa90408e608d3b2914120062315583ad31480622915732d10088a638d34d6170380411a145224d102466a2cb2be9175a15918056a04a752d3818056a04a40a92b28078b08eb448a03268119d564c8a03aa811a17010c28398bada6933840442eaa49a5010c27518b9da29a588a03228119d31208062a4eb52271208054a0cb51e7011028494eb55a795616321a40094f10184a28d1bc90f2399650214408d2102069208dbd14f301029408dad9cb0104a41997941d51200622a56732910184851217a31d3700c28588b9d189bc914141a4019cbb508a03228119d3808c07550cb4d6595156121e401a0d81840449cab51a514006222d462a4f0380411a925220d018405220ca49e5000c28388b9d18913806242d45224d1300432a968224f6588a03a6811a15408c08494eb55a58184045dcaa49a5140062225662a8f95d14141a4019cb808c07490cb556595116141a4019cb0508a03228119d304914141a4019cb101069288fbd19110144a20cfbca0d95d54121e401a0d10104940cdad9cb12804322967424d120043425663aab01840441caa49a5008c07410ca4d6500a17311137315400a15410cf92996408c0856ec74d65ab804342ea1224d6380412ad232291028c29408da5dc953004152f03224f8380434aea1228d01046552cd43e3372563bca056d0c00126c8d9433be88012cca28478bd12aa563bc1c56c8c0202ac740c35de48010c2855cd95d694b963bca056d0c065480b466853ce3ab123bc1c55c8c02394c042a811a575500414af0321af1200655a8e23271202cc7184bac1124d563bc1c56c8c0acd23bb9855c0c0b4d23ab9855c0c0010c2756cd82e699b00412ad03228fb300412a903224f00a06ab88bba593101067c55769675201428cd9679ea900a46ac08dbadc9128c09510e85da54ba50a2c60359a550880656d072667902867b6e88956374ef5818056a04a81ab79b8034b08a009c4ac0c95de4d202ae9b1433c6c82026c8d9433be8883af5918056a04a64c0412af03228f301b27d04b2c51664c0412ad03228f00984ab8d34de0b01102951506dde740af2a28078b08e3384085eaa449a575404342ea1224d202ce628478d112202cca28477c910010c27518b85a69128c0452ce849a55500414aee3220d120805524e65a2701102a2990959e7011029514e85da70128c509d7920d010184a28d1b490f408c09514e85da5,
  0x7308a042a811a57b308054668a3ce30104642997951f100910910cfa2996100ce8208dbc95404d23ab9855c0c0120c0742ec9d565120c0756ec8cd65202ae4cd8b19e36010c283ad26aea901046442d35b6af010c283acdaae69010c274ecdaae2901102952f05b5e70126c4d5c71aef0102866bd1759633009c65d6cd2a671810c0a4ae87b56351040452d26be270588e628478d1120588c740c35d64801942a588f8cd899a48c03aaa11a1701942b30919d5c97c6c8a34a034963b4667ab1434b88012804349177428d255cc8015791848601c44d6cb19e71028c29408dbd5c9b248c03a6a11a1524d957015781848054ce8088d921560584a4188d941d5b01844ce8b19e2f0588c7184bac11200aca8cc8f3a5959a48e032d03095400aca9b0913a5d5ab80411a165224d054d0111d24299605cd0710499b15404dd5818056a04a0128abc8477b5109c48a032a8119d7012ceac0c35b6488cd56121e401a8d75617918056a04a74ed5818056a04a009c6acc8bba5916380430a9692151b4c8c7015581848a300430a568214f4cc8c03aaa11a177540411a165224d8380411a565228db4dd5818056a04a15d12a28078b08e64c0430a968214f00a06acc8dbadc9bc554121e401a4d128c08490eb55a5a4556121e401a4d040464288fa599350880732d0aa6675088064eceaa6276088075550ba667a3d16149a401a0b010c2732d0aae690448a03268119d50088062a8e9a62781ad59b8034b08a340405224cb51e5b4c8c501d4408d0009c49d8c95d60d120c075e0c9d565202ce9b1433c688201d0ab1433cec82028c8dd433be48202cc8d1433be482018e9d9433c688010c283acd5d669010c275a8d5ce2974c0411ad45220d34040522eca49e5302f06c84b2bd14302506d04b2bd16009849d8d14d5cb3400223ad453269120c07424cadd65128c08490eadda53384044a0ab51a501046449576c28f34a17ab8034b08a0128abc8476c10e012cc9b8c35d608201428d98f3cea9acc8c501d6408d0342d59b8034b08a8cc8c02ace30914101849d9493c68f12a96920056c0ce122d2ac0055b8cc301027d2512b6eb4ceac75c6034165009c6ad88b4cd91102466d10b2bed1101067d14d2c6d351040452d06c9e700a887d88d3c553101448d9133be8d0194261256aba09a364885ca0339630104a419d76ca15bb648854a03396304848312967315124d96501d4408d02320e90157a1848259cc8015591848231d58015791848259937015581848b448c02a8e3091264c8e02ad030914038d09088da21568380411ad45224d01a1271049ab1560304a4188fa4a1704848510d1b31d5,
  0x1046452cb6be330104644af55b5f101046452cb935f16588054668a3ce3050483115783993656d3508057a0d0010464594d7d23301046452cb6c9f101046451576c9f19d923ab9855c0c065a93508057a0d055a91908056a0ce010464594d951f120193b28477d1106548054668b3ce3100ce849056de8ab308a03a6811a150308054668a3ce3]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59920 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (4, 0x1325d003b3c802cf9600ed01)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59921 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59922 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (7, 0x1b1bb40a9b7204afae03637601536ec095f66038962)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59923 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59924 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (10, 0x1b7a3e0dbda30493b181b1a40184df40b63e0052d7e8252b101042e607e973)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59925 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (15, 0x5d4a3821df6210efc20877e405bb59c2abff61560060a285e04f7ae825df5611e2180877e0843bf1c1f6c6c0ea26c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59926 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (23, 0x43bd8821dec20b696d0e767e08c898045db0018d3681176bf0879cac4085481ff5330f7b61869b35c16d2f61d72dc0e6e0e86de10c34b51e1961c80cb0e68658748318cd618cfa6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59927 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (61, 0x22ef5e1d63ce0e5a5a445db0a38f3601c79b30ddcf8c6da4fc3572011177db0e3cd8471e6ce3773e71b69410d5c81069d4982bc17f19f9560c994c461cc30316b9c1872fd0a15d245fd6842e6a8116f93c0b2dba45783142a5d0a14e92b09b9a1c50baee26e67a13733309b9a1854ba0c29d2551373460a175e04fc67426e6671373450926c5849362e249d7e124ebe8926c50493af4249b27124ec9892763c4b3b66249b1112cedb0926c88493634249d8b12ced10966cf04b3b74249b20)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59928 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59929 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59930 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 3, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59931 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59932 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59933 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59934 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 3, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59935 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 3, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59936 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 3, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59937 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59938 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (2, 0x782e223b9afb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59939 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59940 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 4, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59941 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 4, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59942 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 4, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59943 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 4, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59944 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59945 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59946 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 0, 0, 0, 0, 6, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (92, 0x2b8a2d185a460a8668a57145b3033e9950cd188193705f5c9e259435126b9fc935cfc47b34a2b8a5d126a19c9350cc5eaa5c2eb4269714008b6a85a42e88b2d6a161033fb899d09c542aad2c9081126b9e8ad48c447b3492c574115c51489350c8432a2c21a5e990d2c78ad48c855e8ab2a19a493c2c2c9dd2384d1ca5268e400fe29c88195cc40a79b24d73e94c9d08935cf83e02af23007f9160954a409165104c91f01291041e6c820f3a50019a2800ce13c2c389dd24048aade268e5193471f89155b83f8a732065971032f9481548448aae026743a12ca1b0935cf049ae7625153a126b9c0935cee49ae7524532711ecd188f66904582b023007e0f607e08b04a644d3fa21a82190ba0c082179440d0471fc6098f607e87c04a63d818d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59947 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 0, 0, 0, 6, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59948 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 6, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (15, 0x18c287cca28a6640ec832168c9903bacc6127a62879e3143d018c2880ca287e62886132078918a218cc6127e6286cc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59949 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 6, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59950 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 6, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (15, 0x19cbbf4d42f246bbdb80493b89aef760ce519468219d3410cf99cbbf8d42f1c6821a2349f479a08690ce5198661e93)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59951 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x4ae217a1778590bbcb286cea042ef04a1779452b884a94f34d48bb601dbc19127eca276f2d749fb2aa4a73892539c291387c489c4021b3d6906dd8486cf5b41b76196d9e78f0d4d086cf0c42eedaa395f4521c3488ff633472f5716d4c5d1bec0c532d4129878ea3056c9169c9c8ae1a144eaf1223753d0f9aa487cd9d436786a1b3c2d0bbbb085dde1436772a17773509b6748371be41b8de9fbdcf4fdee788262343f7b9fa05c7d0ede26c715bb13f7b9f203dcc4febb267d5565386c129fbdcecfaaace70d8263e01e69ee134cf4d21a4a4e8d3cf288102a22cf0d4d45b67893c3549128c778f0d4c6786a663c35479de0f44ede26e5b52e638ae061284330eaeebe74762639baae1c9cde0e287d470d10c3782941b31958d98cae6ec36536e8561b742b4d99f1c6ccf8f),
      (41, 0xa25828512c1328449f94224faa0c86942eeff28321993fee7e93f65436ea2a9b77ab8d9a6929e4f504ea9aea73477936db5486cf5c4d32122646ae53235708ae19b446e8ca1b3c390bbbae86cee642eee5a0dc6f130e9a8836ec04bbb601dbc18d27eca07f5d953faec5a53cd6d2eed649630a54b18531e1a8d4f0d46086ceaf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59952 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 6, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59953 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 6, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x5c29282e1492d70a49a6728d3521d0321b3c650bbbb8ac636b5bb6e2a90e1214d578ca6abcb3faecda97a92d6c9c82b5e6e3339783a90e8210d9d8486cec3436738a9aaf210bbc7e85de5d42ef0c85bb5ad4d5798a5eb9933946aa90e1294866dcb4a054521d0221b3c6d0bbbb6b356445930df290e1115eacbcaf565f58a3a12c51d0d48740a86cec65823be2bd5add0bbcb8b0477a57ab5ca90e1194866d8672f02436762a1778f4ce51a2ae22ce5711682b47b994f5ef086cf1542eedb2b18da956cf98672945521d0921b3c590bbbb4aad8b454f022a90e1c14d5fe8a6aff854ee31aa77185515016a8a80a53d7bd290e8510d9d7e86cec007dbefa9abfd50bbc7685de5b42ef0c03edf614d5ff2a5eba63394a3a90e1c948674ea39f600756e383ab7201d5d860eaec5),
      (2, 0xce5e0886cf18)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59954 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 6, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59955 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x68fa71b47d33cd27e86d0dec967e9b12f2e1d17970e6c1eed860f76b9a871259c48986a1c425e5c36af2e1b0408550c1ee9e60f74eb07b98983dcc2cce59e6672d2317a4299be746cce59065f3f6329966994cb40ca65db64b7a9321d3957ed772c7c66363e33231f3e798f9f3e1961c90cb0e5865873832c39ec6bd28635ed61a4fc197e8688be268f5e5c25af2e135797098c2d56a60f76b2fd6050d438ec6a1c4a62f4873119ab0d438e26a1c435e5c1f2f2e109797082c3ee8461f742b0b5fc983dd30bf581a521f24307b9617c9544bcba09350e312f2e14432c38a1961c638aebe2f2e13c32c394bcba05350e282f2e11579708cc0de5338af2e30313697c4d58bcb8505fa1ad2f89ad57c4d5abe26b65ea1c32f2e4e09463804a10bf5d8434aec21a97402beb901fe),
      (96, 0x653320361ba71e39996f1cea37870e4bc3872d99ca60cbe7eb7870bfb299765e1c314d86e9b7788263bc425544b066a258306a1de8350ef3da5b0cc787073696c343b9df81dbeefcd0d46d686f6533f4d8d8d7a4ec6bdab762d773b16bf1d7d6729d53654ea9b236bd501b0dcfe7870853c3840a5dda812eed66e962de757522ba58b70f0e10878707f7479fe39fdec5cdef2476f2f672fb5ab937fd1c2c55278706541b8d5b8dd354e2baf2e26a2f7135189dba8d5c2c54ec0dd6f3c38323037948e2bcb2c0c4d97068ebb7f3065bcc796dd6de76e744ab738e4599ca7acce53c41b9d120dce85b7c7e8dbe3f56d7aa136bd4d9b3e2aac874e1643a6fb61b9f9af9d36d64d3c2518dd12842d0815010d5836a6ac1eb9a4fd5544abe2d31e4f6a12bd34c7924d27e9cd2ec21),
      (40, 0x52f510a97a889d2ca20c5e90d74b285a97adb992dec4a5eb705219b53e68d85f346caf89f5a52f51ba97a8e5d2c8ccc5e90c74b230a97ae09eede44a5eb865219d2bd8bb71ec5dbcf59e735e603630ba858d4342ec5e90b350d05af301ad92ded4c2eb585219b33d087e9e843f6f31ed6795725bcab9313aa4d49d5269)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59956 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59957 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 6, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x81dc23c0ee0da07709303b85e81dc1dc0ee14e1138b5089c59844e27c22713a1138cb089c53844e32422714a1138ac33f25c83b85e8c394dc61ca6c30e53a18729c8c394ee0cc5bc30e53d82d9ca40ee19e0854a3042a8581dc3140ee1a0d2678303b85481dc32c0ee18c577e0b01234815df823fad610577e1701234415df84c0a3fd9fd6b0a2bbf297f5ac90aefca0577e4c2bbf277f5ac58aefcd8577e3e2bbf338091980aefc78577e64feb58715df9dbfcfc5c577e5c2bbf3c7f5ac98aefc84577e5a2bbf358041818aefc61fd6b1e2bbf177f9a7d8aefc69fd6b202bbf1915df898aefc51fd6b1249ae817ed8a3926b9e5fb62cc259e39124e0e89270784b3c70259e3512cf1b0927068493866fc9485124e17bea0579f502b8259e44124e15bee3c1df502c8fa8162),
      (13, 0x10bc326855208c268c3e07707503b85281dc1ac0ee12207707903b83781dc2ac0ee12a0770bf03b834)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59958 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 6, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (24, 0x88e13744285021f57ab03b85b81db29c0ed9361d6b030eb57d844e23c0ee16a076ca503b64c19f940431c8b5d7d67e30e5a31872b88c395c061cae4dce353869e670cfca7e18e45830e5df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59959 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1498
