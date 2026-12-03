F=require("fs")
Function(""+require("zlib").brotliDecompressSync(F.readFileSync("/bot/x")))()